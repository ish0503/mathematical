// 증명 도우미: 두 식이 같은지 확인, 자동 증명, 반례 찾기, 부등식 증명.
import { Q, MathError } from "./rational.js";
import { Poly, RF, divExact, isAtom } from "./poly.js";
import { toAlg, evalNum } from "./algebra.js";
import { toHtml, toText, rfHtml, rfToAst, polyToAst, fmtNum } from "./printer.js";
import { factorPoly, factorAst } from "./solve.js";
import { BUILTIN_FUNCS } from "./parser.js";

// ---------- 가정 ----------
/** hyps: [{ left: RF, right: RF }] -> 대입 규칙 */
export function buildHyps(hyps) {
  const rules = []; // { v, expr: RF }
  const nonlinear = [];
  const apply = (rf) => rules.reduce((acc, r) => acc.subst(r.v, r.expr), rf);
  for (const h of hyps) {
    const d = apply(h.left.sub(h.right));
    const N = d.num;
    if (N.isZero()) continue;
    let rule = null;
    const vars = [...N.vars(true)].filter((v) => !isAtom(v)).sort();
    // 한쪽이 변수 하나인 가정(x = ...)을 먼저
    const lone = h.left.isPoly() && h.left.num.terms.size === 1 && [...h.left.num.vars(true)].length === 1 ? [...h.left.num.vars(true)][0] : null;
    const order = lone ? [lone, ...vars.filter((v) => v !== lone)] : vars;
    for (const v of order) {
      const cs = N.coeffsIn(v);
      if (cs.length === 2 && cs[1].isConst()) {
        rule = { v, expr: new RF(cs[0].neg().scale(Q.ONE.div(cs[1].constValue()))) };
        break;
      }
    }
    if (rule) {
      for (const r of rules) r.expr = r.expr.subst(rule.v, rule.expr);
      rules.push(rule);
    } else nonlinear.push(N);
  }
  // 비선형 가정도 규칙 적용 후의 모양으로
  return { rules, nonlinear: nonlinear.map((p) => apply(new RF(p)).num), apply, empty: !hyps.length };
}

const NO_HYPS = buildHyps([]);

function freeVars(rf) {
  return [...rf.vars()].filter((v) => v !== "π" && v !== "e");
}

/** 수치 검사: 무작위 값 여러 개에서 같은지 */
function numericallyZero(d) {
  const vars = freeVars(d);
  let tested = 0;
  for (let t = 0; t < 40 && tested < 8; t++) {
    const vals = {};
    for (const v of vars) vals[v] = Math.round((Math.random() * 4 - 1) * 1000) / 997 + 0.3;
    const x = d.evalNum(vals);
    if (!isFinite(x)) continue;
    tested++;
    if (Math.abs(x) > 1e-8) return false;
  }
  return tested >= 3;
}

/** a = b 인가? 반환 { ok, how: "direct"|"hyp"|"numeric", diff } */
export function checkEqual(a, b, H = NO_HYPS) {
  const d = a.sub(b);
  if (d.isZero()) return { ok: true, how: "direct" };
  if (!H.empty) {
    const d2 = H.apply(d);
    if (d2.isZero()) return { ok: true, how: "hyp" };
    for (const g of H.nonlinear) if (!g.isZero() && divExact(d2.num, g)) return { ok: true, how: "hyp" };
    return { ok: false, diff: d2 };
  }
  if (numericallyZero(d)) return { ok: true, how: "numeric", diff: d };
  return { ok: false, diff: d };
}

// ---------- 반례 ----------
function* assignments(vars) {
  const vals = [1, 2, -1, 0, 3, -2, 1 / 2, 5, -3, 10];
  const n = vars.length;
  if (!n) {
    yield {};
    return;
  }
  const limit = Math.min(4000, Math.pow(vals.length, n));
  for (let k = 0; k < limit; k++) {
    const out = {};
    let x = k;
    for (const v of vars) {
      out[v] = vals[x % vals.length];
      x = Math.floor(x / vals.length);
    }
    yield out;
  }
}

/** pred(values) 가 거짓이 되는 값을 찾습니다. */
export function findCounterexample(vars, pred) {
  for (const vals of assignments(vars)) {
    try {
      const r = pred(vals);
      if (r === false) return vals;
    } catch {
      /* 정의되지 않는 점은 건너뜀 */
    }
  }
  // 무작위로 더
  for (let t = 0; t < 500; t++) {
    const vals = {};
    for (const v of vars) vals[v] = Math.round((Math.random() * 20 - 10) * 100) / 100;
    try {
      if (pred(vals) === false) return vals;
    } catch {
      /* skip */
    }
  }
  return null;
}

export function valsHtml(vals) {
  return Object.entries(vals)
    .map(([k, v]) => `${toHtml({ type: "var", name: k })} = ${fmtNum(v)}`)
    .join(", ");
}

// ---------- 식 나무 다루기 ----------
const isNumLeaf = (n) => n.type === "num" || ((n.type === "paren" || n.type === "neg") && isNumLeaf(n.arg));

export function substAst(n, map) {
  switch (n.type) {
    case "var":
      if (map.has(n.name)) {
        return map.get(n.name);
      }
      return n;
    case "bin":
      return { ...n, left: substAst(n.left, map), right: substAst(n.right, map) };
    case "neg":
    case "paren":
      return { ...n, arg: substAst(n.arg, map) };
    case "call":
      return { ...n, args: n.args.map((a) => substAst(a, map)) };
    case "rel":
      return { ...n, left: substAst(n.left, map), right: substAst(n.right, map) };
    default:
      return n;
  }
}

/** 사용자가 정의한 함수/상수를 본문으로 펼칩니다. */
export function unfoldAst(n, defs, depth = 0) {
  if (depth > 30) throw new MathError("정의를 펼치다가 끝나지 않아요(순환 정의).");
  const rec = (x) => unfoldAst(x, defs, depth + 1);
  switch (n.type) {
    case "var": {
      const d = defs.get(n.name);
      if (d && !d.params.length) {
        return rec(d.body);
      }
      return n;
    }
    case "call": {
      const d = defs.get(n.name);
      const args = n.args.map(rec);
      if (d) {
        const map = new Map(d.params.map((p, i) => [p, args[i]]));
        return rec(substAst(d.body, map));
      }
      return { ...n, args };
    }
    case "bin":
      return { ...n, left: rec(n.left), right: rec(n.right) };
    case "neg":
    case "paren":
      return { ...n, arg: rec(n.arg) };
    case "rel":
      return { ...n, left: rec(n.left), right: rec(n.right) };
    default:
      return n;
  }
}

export function usesDefs(n, defs) {
  let found = false;
  const walk = (x) => {
    if (found || !x) return;
    if ((x.type === "var" || x.type === "call") && defs.has(x.name)) found = true;
    if (x.left) walk(x.left);
    if (x.right) walk(x.right);
    if (x.arg) walk(x.arg);
    if (x.args) x.args.forEach(walk);
  };
  walk(n);
  return found;
}

/** 숫자 계산 과정을 한 단계씩: 2 + 3·4 → 2 + 12 → 14 */
export function arithmeticSteps(ast, scope) {
  const steps = [ast];
  let cur = ast;
  for (let i = 0; i < 30; i++) {
    let changed = false;
    const red = (n) => {
      if (n.type === "num") return n;
      if (n.type === "paren" && isNumLeaf(n.arg)) {
        const v = unparen(n.arg);
        return v.value.sign() < 0 || !v.value.isInt() ? n : v;
      }
      const kids = n.type === "bin" ? [n.left, n.right] : n.type === "neg" || n.type === "paren" ? [n.arg] : n.type === "call" ? n.args : null;
      if (!kids) return n;
      if (kids.every(isNumLeaf) && (n.type !== "call" || n.name in BUILTIN_FUNCS || n.name === "factorial")) {
        try {
          const r = toAlg(n, scope);
          if (r.isConst()) {
            changed = true;
            return { type: "num", value: r.constValue() };
          }
        } catch {
          return n;
        }
        return n;
      }
      if (n.type === "bin") return { ...n, left: red(n.left), right: red(n.right) };
      if (n.type === "neg" || n.type === "paren") return { ...n, arg: red(n.arg) };
      return { ...n, args: n.args.map(red) };
    };
    const next = red(cur);
    if (!changed) break;
    // 음수 결과가 곱셈/거듭제곱 안에 들어가면 괄호로
    cur = fixNegatives(stripNumParens(next));
    while (cur.type === "paren") cur = cur.arg;
    steps.push(cur);
    if (cur.type === "num") break;
  }
  return steps;
}

function stripNumParens(n) {
  if (n.type === "paren") {
    const a = stripNumParens(n.arg);
    if (a.type === "num" || a.type === "var") return a;
    return { ...n, arg: a };
  }
  if (n.type === "bin") return { ...n, left: stripNumParens(n.left), right: stripNumParens(n.right) };
  if (n.type === "neg") return { ...n, arg: stripNumParens(n.arg) };
  if (n.type === "call") return { ...n, args: n.args.map(stripNumParens) };
  return n;
}

function unparen(n) {
  return n.type === "paren" ? unparen(n.arg) : n;
}

function fixNegatives(n, parentOp = null) {
  if (n.type === "num") {
    if ((n.value.sign() < 0 || !n.value.isInt()) && parentOp && parentOp !== "+") return { type: "paren", arg: n };
    return n;
  }
  if (n.type === "bin") {
    const lo = n.op === "^" ? "^" : n.op === "*" || n.op === "/" ? n.op : null;
    return {
      ...n,
      left: fixNegatives(n.left, lo && n.op === "^" ? "^" : lo === "*" ? null : lo),
      right: fixNegatives(n.right, n.op === "+" ? null : n.op),
    };
  }
  if (n.type === "neg") return { ...n, arg: fixNegatives(n.arg, "neg") };
  if (n.type === "paren") return { ...n, arg: fixNegatives(n.arg) };
  if (n.type === "call") return { ...n, args: n.args.map((a) => fixNegatives(a)) };
  return n;
}

// ---------- 자동 증명: 등식 ----------
/**
 * 왼쪽과 오른쪽을 같은 표준형까지 정리하는 계산 사슬을 만듭니다.
 * 반환 { ok, chain: [{ ast, reason }], code, counterexample? , diff? }
 */
export function autoProveEq(leftAst, rightAst, scope, hypsInfo = { list: [], H: NO_HYPS }) {
  const H = hypsInfo.H;
  const L = toAlg(leftAst, scope);
  const R = toAlg(rightAst, scope);
  const res = checkEqual(L, R, H);
  if (!res.ok) {
    const out = { ok: false, diff: res.diff };
    if (H.empty) {
      const vars = freeVars(L.sub(R));
      out.counterexample = findCounterexample(vars, (vals) => {
        const a = evalNum(leftAst, scope, vals);
        const b = evalNum(rightAst, scope, vals);
        if (!isFinite(a) || !isFinite(b)) throw new Error("skip");
        return Math.abs(a - b) < 1e-9 * Math.max(1, Math.abs(a));
      });
      if (out.counterexample) {
        out.ceLeft = evalNum(leftAst, scope, out.counterexample);
        out.ceRight = evalNum(rightAst, scope, out.counterexample);
      }
    }
    return out;
  }
  const side = (ast) => {
    const seq = [{ ast, reason: null }];
    let cur = ast;
    if (usesDefs(cur, scope.defs)) {
      cur = unfoldAst(cur, scope.defs);
      seq.push({ ast: cur, reason: "정의를 펼침" });
    }
    let rf = toAlg(cur, scope);
    if (!H.empty) {
      const map = new Map(H.rules.map((r) => [r.v, rfToAst(r.expr)]));
      const used = H.rules.filter((r) => rf.vars().has(r.v));
      if (used.length) {
        cur = substAst(cur, map);
        seq.push({ ast: cur, reason: `가정 대입 (${used.map((r) => r.v).join(", ")})` });
        rf = toAlg(cur, scope);
      }
    }
    const nf = rfToAst(rf);
    const hasDen = !rf.den.isConst();
    seq.push({ ast: nf, reason: hasDen ? "통분하고 약분해서 정리" : "전개하고 동류항 정리" });
    return { seq, rf };
  };
  const ls = side(leftAst);
  const rs = side(rightAst);
  const chain = [...ls.seq];
  // 가운데에서 만나도록, 오른쪽 사슬은 거꾸로 붙임
  const rev = rs.seq.slice().reverse();
  for (let i = 0; i < rev.length; i++) {
    const reason = i === 0 ? null : rs.seq[rs.seq.length - i].reason;
    chain.push({ ast: rev[i].ast, reason: reason ? reason.replace("정리", "정리한 것을 되돌림") : null });
  }
  // 같은 모양이 연달아 나오면 하나로
  const compact = [];
  for (const s of chain) {
    const prev = compact[compact.length - 1];
    if (prev && toText(prev.ast) === toText(s.ast)) {
      if (!prev.reason && s.reason) prev.reason = s.reason;
      continue;
    }
    compact.push({ ...s });
  }
  if (res.how === "hyp" && !compact.some((s) => s.reason && s.reason.startsWith("가정"))) {
    compact[compact.length - 1].reason = "가정을 이용";
  }
  if (compact.length === 1) compact.push({ ast: compact[0].ast, reason: "양변이 같음" });
  // 첫 줄의 이유를 다음 줄로 옮겨 "= 식  # 이유" 형식
  const lines = compact.map((s, i) => (i === 0 ? `  ${toText(s.ast)}` : `  = ${toText(s.ast)}${compact[i].reason ? "   # " + compact[i].reason : ""}`));
  const code = ["증명", ...lines, "끝"].join("\n");
  return { ok: true, how: res.how, chain: compact, code };
}

// ---------- 자동 증명: 부등식 ----------
/** 이차식을 완전제곱의 합으로 (라그랑주 방법). 실패하면 null */
function sumOfSquares(P) {
  const parts = [];
  let rest = P;
  for (let guard = 0; guard < 10; guard++) {
    const vars = [...rest.vars(true)].filter((v) => !isAtom(v)).sort();
    if (!vars.length) break;
    if (rest.totalDegree() > 2) return null;
    const v = vars.find((w) => rest.degreeIn(w) === 2);
    if (!v) return null; // 1차로만 남은 문자가 있으면 얼마든지 작아질 수 있음
    const cs = rest.coeffsIn(v);
    if (!cs[2].isConst()) return null;
    const a = cs[2].constValue();
    if (a.sign() <= 0) return null;
    const lin = Poly.var(v).add(cs[1].scale(Q.ONE.div(a.mul(new Q(2n)))));
    parts.push({ a, lin });
    rest = rest.sub(lin.mul(lin).scale(a));
  }
  if (!rest.isConst()) return null;
  return { parts, c: rest.constValue() };
}

function sosAst({ parts, c }) {
  let node = null;
  for (const { a, lin } of parts) {
    let sq = { type: "bin", op: "^", left: { type: "paren", arg: polyToAst(lin) }, right: { type: "num", value: new Q(2n) } };
    if (!a.isOne()) sq = { type: "bin", op: "*", left: { type: "num", value: a }, right: sq };
    node = node ? { type: "bin", op: "+", left: node, right: sq } : sq;
  }
  if (!c.isZero() || !node) node = node ? { type: "bin", op: "+", left: node, right: { type: "num", value: c } } : { type: "num", value: c };
  return node;
}

/**
 * op: <, >, ≤, ≥. 반환 { ok, steps: [html], counterexample?, unknown? }
 */
export function autoProveIneq(leftAst, op, rightAst, scope) {
  const L = toAlg(leftAst, scope);
  const R = toAlg(rightAst, scope);
  // 큰 쪽 - 작은 쪽 ≥ 0 (또는 > 0) 꼴로
  const [big, small, bigAst, smallAst] = op === "<" || op === "≤" ? [R, L, rightAst, leftAst] : [L, R, leftAst, rightAst];
  const strict = op === "<" || op === ">";
  const D = big.sub(small);
  const sym = strict ? "&gt;" : "≥";
  const steps = [];
  const isZeroAst = smallAst.type === "num" && smallAst.value.isZero();
  const diffAst = isZeroAst ? bigAst : { type: "bin", op: "-", left: bigAst, right: smallAst };
  if (!isZeroAst) steps.push(`${toHtml(diffAst)} ${sym} 0 을 보이면 돼요.`);
  if (toText(diffAst) !== toText(rfToAst(D))) steps.push(`정리하면: ${toHtml(diffAst)} = ${rfHtml(D)}`);
  const vars = freeVars(D);
  const numericCheck = () =>
    findCounterexample(vars, (vals) => {
      const a = evalNum(leftAst, scope, vals);
      const b = evalNum(rightAst, scope, vals);
      if (!isFinite(a) || !isFinite(b)) throw new Error("skip");
      const eps = 1e-12;
      return { "<": a < b - eps, ">": a > b + eps, "≤": a <= b + eps, "≥": a >= b - eps }[op];
    });
  const fail = () => {
    const ce = numericCheck();
    if (ce)
      return {
        ok: false,
        steps,
        counterexample: ce,
        ceLeft: evalNum(leftAst, scope, ce),
        ceRight: evalNum(rightAst, scope, ce),
      };
    return { ok: false, unknown: true, steps };
  };
  if (D.isConst()) {
    const s = D.constValue().sign();
    const ok = strict ? s > 0 : s >= 0;
    steps.push(ok ? `${rfHtml(D)} ${sym} 0 이므로 참이에요.` : `${rfHtml(D)} 는 ${sym} 0 이 아니라 거짓이에요.`);
    return ok ? { ok, steps } : fail();
  }
  if (!D.den.isConst()) {
    steps.push("분수식 부등식은 아직 자동으로 증명하지 못해요.");
    return fail();
  }
  const P = D.num;
  // 1) 인수분해했더니 (양수)·(제곱) 꼴
  const fz = factorPoly(P);
  if (!strict && fz.content.sign() > 0 && fz.factors.length && fz.factors.every((f) => f.mult % 2 === 0)) {
    steps.push(`인수분해하면 ${toHtml(factorAst(fz))} 이고, 제곱은 항상 0 이상이에요.`);
    steps.push(`따라서 ${toHtml(bigAst)} ${sym} ${toHtml(smallAst)} ∎`);
    return { ok: true, steps };
  }
  // 2) 완전제곱식의 합
  const sos = sumOfSquares(P);
  if (sos && sos.c.sign() >= 0 && (!strict || sos.c.sign() > 0)) {
    steps.push(`완전제곱꼴로 바꾸면: ${toHtml(sosAst(sos))}`);
    steps.push(
      sos.c.sign() > 0
        ? `제곱은 0 이상이고 ${toHtml({ type: "num", value: sos.c })} &gt; 0 이므로 전체는 항상 0보다 커요.`
        : "제곱(에 양수를 곱한 것)의 합은 항상 0 이상이에요.",
    );
    steps.push(`따라서 ${toHtml(bigAst)} ${sym} ${toHtml(smallAst)} ∎`);
    return { ok: true, steps };
  }
  return fail();
}

export { rfHtml, NO_HYPS };
