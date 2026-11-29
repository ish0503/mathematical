// 식 나무(AST) -> 표준형(RF) 변환, 숫자 계산, 미분.
import { Q, MathError, bgcd } from "./rational.js";
import { Poly, RF, atoms, isAtom, makeAtom, sqrtRF, NUMERIC_FNS } from "./poly.js";
import { BUILTIN_FUNCS } from "./parser.js";
import { toText, polyToAst, rfText } from "./printer.js";

const labelOfPoly = (p) => toText(polyToAst(p));

/**
 * scope = { defs: Map<name, {params, body}>, subst: Map<name, RF>, depth }
 */
export function makeScope(defs = new Map()) {
  return { defs, subst: new Map(), depth: 0 };
}

function constInt(rf, what) {
  if (!rf.isConst()) throw new MathError(`${what}에는 숫자만 넣을 수 있어요.`);
  const q = rf.constValue();
  if (!q.isInt()) throw new MathError(`${what}에는 정수만 넣을 수 있어요.`);
  return q.n;
}

export function toAlg(n, scope) {
  switch (n.type) {
    case "num":
      return RF.const(n.value);
    case "paren":
      return toAlg(n.arg, scope);
    case "var": {
      if (scope.subst.has(n.name)) return scope.subst.get(n.name);
      const d = scope.defs.get(n.name);
      if (d) {
        if (d.params.length) throw new MathError(`${n.name} 는 함수예요. ${n.name}(값) 처럼 괄호와 함께 써 주세요.`);
        return withDepth(scope, () => toAlg(d.body, { ...scope, subst: new Map() }));
      }
      return RF.var(n.name);
    }
    case "neg":
      return toAlg(n.arg, scope).neg();
    case "bin": {
      const a = toAlg(n.left, scope);
      if (n.op === "^") return powRF(a, toAlg(n.right, scope));
      const b = toAlg(n.right, scope);
      if (n.op === "+") return a.add(b);
      if (n.op === "-") return a.sub(b);
      if (n.op === "*") return a.mul(b);
      if (n.op === "/") {
        if (b.isZero()) throw new MathError("0으로 나눌 수 없어요.");
        return a.div(b);
      }
      break;
    }
    case "call":
      return callAlg(n, scope);
    case "rel":
    case "and":
      throw new MathError("여기에는 등식이 아니라 식이 와야 해요.");
  }
  throw new MathError("이 식을 이해하지 못했어요.");
}

function withDepth(scope, f) {
  if (scope.depth > 60) throw new MathError("정의가 자기 자신을 계속 불러요(순환 정의).", "정의 안에서 자기 이름을 쓰지 않았는지 확인해 보세요.");
  scope.depth++;
  try {
    return f();
  } finally {
    scope.depth--;
  }
}

function powRF(a, e) {
  if (!e.isConst()) throw new MathError("변수가 들어간 지수는 아직 기호로 계산하지 못해요.", "숫자 지수(예: x^3)를 쓰거나, 값을 넣어 계산해 보세요.");
  const q = e.constValue();
  if (q.isInt()) {
    if (q.n > 2000n || q.n < -2000n) throw new MathError("지수가 너무 커요.");
    if (a.isZero() && q.n < 0n) throw new MathError("0의 음수 거듭제곱은 정의되지 않아요.");
    return a.pow(Number(q.n));
  }
  if (q.d === 2n) {
    const s = sqrtRF(a, labelOfPoly);
    return s.pow(Number(q.n));
  }
  throw new MathError("지수는 정수나 ½ 단위(예: x^(1/2))만 기호로 계산할 수 있어요.");
}

function factorialBig(n) {
  if (n < 0n) throw new MathError("음수의 계승(!)은 정의되지 않아요.");
  if (n > 3000n) throw new MathError("계승(!)을 하기엔 수가 너무 커요.");
  let r = 1n;
  for (let i = 2n; i <= n; i++) r *= i;
  return r;
}

function callAlg(n, scope) {
  const user = scope.defs.get(n.name);
  if (user && !(n.name in BUILTIN_FUNCS && !user)) {
    if (user.params.length !== n.args.length)
      throw new MathError(`${n.name} 에는 값이 ${user.params.length}개 필요한데 ${n.args.length}개를 넣었어요.`);
    const sub = new Map();
    user.params.forEach((p, i) => sub.set(p, toAlg(n.args[i], scope)));
    return withDepth(scope, () => toAlg(user.body, { ...scope, subst: sub }));
  }
  const fn = n.name === "factorial" ? "factorial" : BUILTIN_FUNCS[n.name];
  const args = n.args.map((a) => toAlg(a, scope));
  const need = (k) => {
    if (args.length !== k) throw new MathError(`${n.name} 에는 값이 ${k}개 필요해요.`);
  };
  switch (fn) {
    case "sqrt":
      need(1);
      return sqrtRF(args[0], labelOfPoly);
    case "factorial":
      return RF.const(new Q(factorialBig(constInt(args[0], "계승(!)"))));
    case "abs":
      need(1);
      if (args[0].isConst()) return RF.const(args[0].constValue().abs());
      return atomOf("abs", args[0]);
    case "gcd":
    case "lcm": {
      if (args.length < 2) throw new MathError(`${n.name} 에는 값이 2개 이상 필요해요.`);
      const ints = args.map((a) => constInt(a, n.name));
      let r = ints[0] < 0n ? -ints[0] : ints[0];
      for (const x of ints.slice(1)) {
        if (fn === "gcd") r = bgcd(r, x);
        else {
          const g = bgcd(r, x);
          r = g === 0n ? 0n : (r / g) * (x < 0n ? -x : x);
        }
      }
      return RF.const(new Q(r));
    }
    case "mod": {
      need(2);
      const a = constInt(args[0], "mod");
      const b = constInt(args[1], "mod");
      if (b === 0n) throw new MathError("0으로 나눈 나머지는 정의되지 않아요.");
      const bb = b < 0n ? -b : b;
      return RF.const(new Q(((a % bb) + bb) % bb));
    }
    case "comb":
    case "perm": {
      need(2);
      const a = constInt(args[0], n.name);
      const b = constInt(args[1], n.name);
      if (b < 0n || a < 0n || b > a) return RF.const(0);
      let r = 1n;
      for (let i = 0n; i < b; i++) r *= a - i;
      if (fn === "comb") r /= factorialBig(b);
      return RF.const(new Q(r));
    }
    case "min":
    case "max": {
      if (!args.length) throw new MathError(`${n.name} 에 값을 넣어 주세요.`);
      if (!args.every((a) => a.isConst())) throw new MathError(`${n.name} 에는 숫자만 넣을 수 있어요.`);
      let best = args[0].constValue();
      for (const a of args) {
        const c = a.constValue();
        if (fn === "min" ? c.cmp(best) < 0 : c.cmp(best) > 0) best = c;
      }
      return RF.const(best);
    }
    case "floor":
    case "ceil": {
      need(1);
      if (!args[0].isConst()) throw new MathError(`${n.name} 에는 숫자만 넣을 수 있어요.`);
      const c = args[0].constValue();
      let f = c.n / c.d;
      if (c.n < 0n && f * c.d !== c.n) f -= 1n;
      if (fn === "ceil" && f * c.d !== c.n) f += 1n;
      return RF.const(new Q(f));
    }
    case "sin":
    case "tan":
    case "asin":
    case "atan":
      need(1);
      if (args[0].isZero()) return RF.const(0);
      return atomOf(fn, args[0]);
    case "cos":
      need(1);
      if (args[0].isZero()) return RF.const(1);
      return atomOf(fn, args[0]);
    case "exp":
      need(1);
      if (args[0].isZero()) return RF.const(1);
      return atomOf(fn, args[0]);
    case "ln":
    case "log":
    case "log2":
    case "acos":
      need(1);
      if (fn !== "acos" && args[0].isConst() && args[0].constValue().isOne()) return RF.const(0);
      return atomOf(fn, args[0]);
  }
  throw new MathError(`'${n.name}' 라는 함수는 아직 정의되지 않았어요.`, `먼저 '정의 ${n.name}(x) = ...' 처럼 정의해 보세요.`);
}

function atomOf(fn, arg) {
  return RF.var(makeAtom(fn, arg, rfText(arg)));
}

// ---------- 숫자 계산 (근삿값) ----------
export function evalNum(n, scope, values = {}) {
  const ev = (x, vals = values) => evalNum(x, scope, vals);
  switch (n.type) {
    case "num":
      return n.value.toNumber();
    case "paren":
      return ev(n.arg);
    case "var": {
      if (n.name in values) return values[n.name];
      const d = scope.defs.get(n.name);
      if (d && !d.params.length) return withDepth(scope, () => evalNum(d.body, scope, {}));
      if (n.name === "π") return Math.PI;
      if (n.name === "e") return Math.E;
      throw new MathError(`${n.name} 의 값을 몰라서 숫자로 계산할 수 없어요.`);
    }
    case "neg":
      return -ev(n.arg);
    case "bin": {
      const a = ev(n.left);
      const b = ev(n.right);
      return { "+": a + b, "-": a - b, "*": a * b, "/": a / b, "^": Math.pow(a, b) }[n.op];
    }
    case "call": {
      const user = scope.defs.get(n.name);
      const args = n.args.map((a) => ev(a));
      if (user) {
        const vals = {};
        user.params.forEach((p, i) => (vals[p] = args[i]));
        return withDepth(scope, () => evalNum(user.body, scope, vals));
      }
      const fn = n.name === "factorial" ? "factorial" : BUILTIN_FUNCS[n.name];
      if (NUMERIC_FNS[fn]) return NUMERIC_FNS[fn](args[0]);
      if (fn === "factorial") {
        let r = 1;
        for (let i = 2; i <= args[0]; i++) r *= i;
        return r;
      }
      if (fn === "min") return Math.min(...args);
      if (fn === "max") return Math.max(...args);
      if (fn === "floor") return Math.floor(args[0]);
      if (fn === "ceil") return Math.ceil(args[0]);
      if (fn === "mod") return ((args[0] % args[1]) + args[1]) % args[1];
      throw new MathError(`'${n.name}' 함수는 숫자로 계산할 수 없어요.`);
    }
  }
  throw new MathError("숫자로 계산할 수 없는 식이에요.");
}

// ---------- 미분 ----------
function derivAtom(name, v) {
  // d(atom)/dv 를 RF 로
  const at = atoms.get(name);
  const u = at.arg;
  const du = derivRF(u, v);
  if (du.isZero()) return RF.const(0);
  const self = RF.var(name);
  switch (at.fn) {
    case "sqrt":
      return du.div(self.mul(RF.const(2)));
    case "sin":
      return du.mul(atomOf("cos", u));
    case "cos":
      return du.mul(atomOf("sin", u)).neg();
    case "tan":
      return du.div(atomOf("cos", u).pow(2));
    case "exp":
      return du.mul(self);
    case "ln":
      return du.div(u);
    case "log":
      return du.div(u.mul(atomOf("ln", RF.const(10))));
    case "atan":
      return du.div(RF.const(1).add(u.pow(2)));
  }
  throw new MathError(`${at.fn} 의 미분은 아직 지원하지 않아요.`);
}

function derivPoly(p, v) {
  let out = RF.const(0);
  for (const { m, c } of p.terms.values()) {
    for (let i = 0; i < m.length; i++) {
      const [w, e] = m[i];
      let dw;
      if (w === v) dw = RF.const(1);
      else if (isAtom(w)) dw = derivAtom(w, v);
      else continue;
      if (dw.isZero()) continue;
      const rest = m.map(([x, k], j) => (j === i ? [x, k - 1] : [x, k])).filter(([, k]) => k > 0);
      const term = new RF(Poly.fromTerms([{ m: rest, c: c.mul(new Q(e)) }]));
      out = out.add(term.mul(dw));
    }
  }
  return out;
}

export function derivRF(f, v) {
  const dn = derivPoly(f.num, v);
  if (f.den.isConst()) return dn.mul(RF.const(Q.ONE.div(f.den.constValue())));
  const dd = derivPoly(f.den, v);
  const n = new RF(f.num);
  const d = new RF(f.den);
  return dn.mul(d).sub(n.mul(dd)).div(d.mul(d));
}
