// 식을 사람이 읽기 좋은 글자(text)나 화면용 HTML 로 바꿉니다.
import { Q } from "./rational.js";
import { atoms, isAtom, RF } from "./poly.js";

const RFk = function (k) {
  return RF.const(k);
};

const P = { rel: 0, sum: 1, neg: 2, mul: 3, pow: 4, post: 5, atom: 6 };

const esc = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

// ---------- 표준형 -> 식 나무 ----------
export function rfToAst(rf) {
  if (rf.den.isConst() && rf.den.constValue().isOne()) return polyToAst(rf.num);
  // 분자·분모에 분수 계수가 있으면 같은 수를 곱해 정수로 (1/2 ÷ √x -> 1/(2√x))
  let L = 1n;
  const g = (a, b) => {
    while (b) [a, b] = [b, a % b];
    return a;
  };
  for (const p of [rf.num, rf.den]) for (const { c } of p.terms.values()) L = (L / g(L, c.d)) * c.d;
  if (L > 1n) rf = { num: rf.num.scale(new Q(L)), den: rf.den.scale(new Q(L)) };
  const numAst = polyToAst(rf.num);
  // 분자 전체가 음수면 -(...)/(...) 로
  return { type: "bin", op: "/", left: numAst, right: polyToAst(rf.den) };
}

function rootNode(n, argAst) {
  if (n === 2) return { type: "call", name: "sqrt", args: [argAst] };
  return { type: "call", name: "root", args: [argAst, { type: "num", value: new Q(BigInt(n)) }] };
}

function varNode(v) {
  if (isAtom(v)) {
    const at = atoms.get(v);
    switch (at.fn) {
      case "root":
        return rootNode(at.n, rfToAst(at.arg));
      case "exp":
        return {
          type: "bin",
          op: "^",
          left: at.base === "e" ? { type: "var", name: "e" } : { type: "num", value: new Q(BigInt(at.base)) },
          right: rfToAst(at.arg),
        };
      case "lnabs":
        return { type: "call", name: "ln", args: [{ type: "call", name: "abs", args: [rfToAst(at.arg)] }] };
      case "sum":
        return { type: "call", name: "합", args: [at.fAst, { type: "var", name: at.k }, rfToAst(at.a), rfToAst(at.b)] };
      case "pow":
        return { type: "var", name: at.label };
      case "vpow":
        {
          const b = rfToAst(at.arg);
          return { type: "bin", op: "^", left: b.type === "var" || (b.type === "num" && b.value.sign() > 0) ? b : { type: "paren", arg: b }, right: rfToAst(at.expo) };
        }
    }
    return { type: "call", name: at.fn, args: [rfToAst(at.arg)] };
  }
  return { type: "var", name: v };
}

export function polyToAst(p) {
  const hasI = (t) => t.m.some(([v]) => v === "ⅈ");
  // 실수 부분을 앞에, i 가 붙은 항을 뒤에: 2 + 3i, cos x + i sin x
  const terms = [...p.sortedTerms()].sort((a, b) => hasI(a) - hasI(b));
  if (!terms.length) return { type: "num", value: Q.ZERO };
  let out = null;
  for (const { m, c } of terms) {
    const neg = c.sign() < 0;
    const a = c.abs();
    // 변수를 앞에, 원자(√2 등)를 뒤에
    const rank = (v) => (isAtom(v) ? (atoms.get(v).fn === "root" ? 3 : 2) : v === "π" || v === "e" ? 0 : v === "ⅈ" ? 0.5 : 1);
    // 숫자의 거듭제곱근은 하나로 합쳐 보여줌: √2·√3 -> √6
    const constRoots = new Map();
    const others = [];
    for (const [v, e] of m) {
      const at = isAtom(v) ? atoms.get(v) : null;
      if (at && at.fn === "root" && at.arg.isConst()) {
        const cur = constRoots.get(at.n) || Q.ONE;
        constRoots.set(at.n, cur.mul(at.arg.constValue().pow(e)));
      } else others.push([v, e]);
    }
    const fs = others.sort((x, y) => rank(x[0]) - rank(y[0]));
    const numer = new Q(a.n);
    const hasFactors = fs.length || constRoots.size;
    let node = numer.isOne() && hasFactors ? null : { type: "num", value: hasFactors ? numer : a };
    for (const [v, e] of fs) {
      const at = isAtom(v) ? atoms.get(v) : null;
      let f;
      if (at && at.fn === "exp" && e !== 1) {
        // (e^x)^2 -> e^(2x)
        f = { ...varNode(v), right: rfToAst(at.arg.mul(RFk(e))) };
      } else f = e === 1 ? varNode(v) : { type: "bin", op: "^", left: varNode(v), right: { type: "num", value: new Q(e) } };
      node = node ? { type: "bin", op: "*", left: node, right: f } : f;
    }
    for (const [k, q] of [...constRoots.entries()].sort((x, y) => x[0] - y[0])) {
      const f = rootNode(k, { type: "num", value: q });
      node = node ? { type: "bin", op: "*", left: node, right: f } : f;
    }
    if (hasFactors && a.d !== 1n) node = { type: "bin", op: "/", left: node, right: { type: "num", value: new Q(a.d) } };
    if (!out) out = neg ? { type: "neg", arg: node } : node;
    else out = { type: "bin", op: neg ? "-" : "+", left: out, right: node };
  }
  return out;
}

// ---------- 출력 ----------
function leftmost(n) {
  switch (n.type) {
    case "bin":
      return leftmost(n.left);
    case "neg":
      return "neg";
    case "num":
      return "num";
    case "var":
      return n.name.length === 1 ? "var1" : "varN";
    case "call":
      return n.name === "sqrt" ? "sqrt" : "call";
    case "paren":
      return "paren";
    default:
      return "other";
  }
}
function rightmost(n) {
  switch (n.type) {
    case "bin":
      return n.op === "*" ? rightmost(n.right) : n.op === "^" ? "pow" : "other";
    case "var":
      return n.name.length === 1 ? "var1" : "varN";
    case "num":
      return n.value.isInt() ? "num" : "frac";
    default:
      return n.type;
  }
}

function canJuxtapose(l, r) {
  const a = rightmost(l);
  const b = leftmost(r);
  if (a === "varN" || a === "neg" || a === "frac") return false;
  if (b === "num" || b === "neg" || b === "varN") return false;
  if (a === "call" && b === "paren") return false;
  if (a === "call" && (b === "var1" || b === "call")) return false;
  if (b === "call" && a !== "num") return false;
  return true;
}

function precOf(n) {
  switch (n.type) {
    case "rel":
    case "and":
      return P.rel;
    case "bin":
      return n.op === "+" || n.op === "-" ? P.sum : n.op === "^" ? P.pow : P.mul;
    case "neg":
      return P.neg;
    case "num":
      return n.value.sign() < 0 ? P.neg : n.value.isInt() ? P.atom : P.mul;
    default:
      return P.atom;
  }
}

function render(n, html) {
  const wrap = (child, minPrec) => {
    const s = render(child, html);
    return precOf(child) < minPrec ? `(${s})` : s;
  };
  const V = (name) => {
    if (name === "ⅈ") return html ? `<span class="v imag">i</span>` : "i";
    if (!html) return name;
    if (/^[A-Za-z]/.test(name)) return `<i>${esc(name)}</i>`;
    return `<span class="v">${esc(name)}</span>`;
  };
  switch (n.type) {
    case "num": {
      const q = n.value;
      if (q.isInt()) return q.sign() < 0 ? (html ? "−" : "-") + (-q.n).toString() : q.n.toString();
      const sgn = q.sign() < 0 ? (html ? "−" : "-") : "";
      const a = q.abs();
      if (html) return `${sgn}<span class="frac"><span>${a.n}</span><span>${a.d}</span></span>`;
      return `${sgn}${a.n}/${a.d}`;
    }
    case "var":
      return V(n.name);
    case "paren":
      return `(${render(n.arg, html)})`;
    case "neg":
      return (html ? "−" : "-") + wrap(n.arg, P.mul);
    case "bin": {
      const { op, left, right } = n;
      if (op === "+" || op === "-") {
        const r = wrap(right, op === "-" ? P.mul : P.sum);
        // a + (-b) 는 a - b 로
        if (op === "+" && right.type === "neg") return `${wrap(left, P.sum)} ${html ? "−" : "-"} ${wrap(right.arg, P.mul)}`;
        return `${wrap(left, P.sum)} ${op === "-" && html ? "−" : op} ${r}`;
      }
      if (op === "*") {
        const l = wrap(left, P.neg);
        const r = wrap(right, P.mul + 1);
        const rWrapped = precOf(right) < P.mul + 1;
        if (rWrapped || canJuxtapose(left, right)) return l + r;
        return `${l}${html ? "·" : "*"}${r}`;
      }
      if (op === "/") {
        if (html) {
          const un = (x) => (x.type === "paren" ? un(x.arg) : x);
          return `<span class="frac"><span>${render(un(left), html)}</span><span>${render(un(right), html)}</span></span>`;
        }
        return `${wrap(left, P.mul)}/${wrap(right, P.mul + 1)}`;
      }
      if (op === "^") {
        const base = wrap(left, P.pow + 1);
        if (html) return `${base}<sup>${render(right, html)}</sup>`;
        return `${base}^${wrap(right, P.atom)}`;
      }
      return "?";
    }
    case "call": {
      if (n.name === "factorial") return wrap(n.args[0], P.atom) + "!";
      if (n.name === "sqrt" || n.name === "루트") {
        const a = n.args[0];
        if (html) return `<span class="sqrt">√<span class="radicand">${render(a, html)}</span></span>`;
        return "√" + wrap(a, P.atom);
      }
      if (n.name === "abs" || n.name === "절댓값") return `|${render(n.args[0], html)}|`;
      if (n.name === "root" && n.args.length === 2 && n.args[1].type === "num" && [3n, 4n].includes(n.args[1].value.n)) {
        const sym = n.args[1].value.n === 3n ? "∛" : "∜";
        const a = n.args[0];
        if (html) return `<span class="sqrt">${sym}<span class="radicand">${render(a, html)}</span></span>`;
        return sym + wrap(a, P.atom);
      }
      const name = html ? `<span class="fn">${esc(n.name)}</span>` : n.name;
      return `${name}(${n.args.map((a) => render(a, html)).join(", ")})`;
    }
    case "rel": {
      const op = html ? { "<": "&lt;", ">": "&gt;" }[n.op] || n.op : n.op;
      return `${render(n.left, html)} ${op} ${render(n.right, html)}`;
    }
    case "and":
      return n.parts.map((p) => render(p, html)).join(html ? " 그리고 " : " and ");
    default:
      return "?";
  }
}

export const toText = (n) => render(n, false);
export const toHtml = (n) => render(n, true);
export const rfText = (rf) => toText(rfToAst(rf));
export const rfHtml = (rf) => toHtml(rfToAst(rf));

export function fmtNum(x) {
  if (!isFinite(x)) return isNaN(x) ? "정의되지 않음" : x > 0 ? "∞" : "-∞";
  if (Number.isInteger(x) && Math.abs(x) < 1e15) return String(x);
  const s = Math.abs(x) >= 1e-4 && Math.abs(x) < 1e12 ? String(Number(x.toPrecision(10))) : x.toExponential(6);
  return s;
}

