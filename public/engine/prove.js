// 증명 도우미: 두 식이 같은지 확인, 자동 증명, 반례 찾기, 부등식 증명.
// 증명을 찾으면 증명서(certificate)를 만들고, kernel.js 가 다시 계산해서 확인합니다.
import { Q, MathError } from "./rational.js";
import { Poly, RF, isAtom, atoms } from "./poly.js";
import { toAlg, evalNum } from "./algebra.js";
import { toHtml, toText, rfHtml, rfText, rfToAst, polyToAst, fmtNum } from "./printer.js";
import { factorPoly, factorAst } from "./solve.js";
import { BUILTIN_FUNCS } from "./parser.js";
import { groebner } from "./groebner.js";
import { kernelCheck } from "./kernel.js";
import { feasible } from "./lp.js";
import { cadProveLinearNonnegative } from "./cad-linear.js";
import { cadProve2DNonnegative } from "./cad-2d.js";
import { exactIneq } from "./solve-ext.js";

// ---------- 가정 ----------
/**
 * hyps: [{ left: RF, right: RF, op }]  op ∈ = ≥ > ≤ < ≠
 * 반환 H = { eqs: [Poly], ineqs: [{ poly, strict }], neqs: [Poly], rules, apply, gb, empty }
 */
export function buildHyps(hyps) {
  const eqs = [];
  const ineqs = [];
  const neqs = [];
  for (const h of hyps) {
    const op = h.op || "=";
    let d = h.left.sub(h.right);
    if (op === "≤" || op === "<") d = d.neg();
    // 분모가 있으면 분모²(> 0)를 곱해도 부호가 같음
    const P = d.den.isConst() ? d.num.scale(Q.ONE.div(d.den.constValue())) : d.num.mul(d.den);
    if (op === "=") eqs.push(d.num);
    else if (op === "≠") neqs.push(P);
    else ineqs.push({ poly: P, strict: op === ">" || op === "<" });
  }
  // 보여주기용 대입 규칙 (x = … 꼴)
  const rules = [];
  const apply = (rf) => rules.reduce((acc, r) => acc.subst(r.v, r.expr), rf);
  for (const P0 of eqs) {
    const N = apply(new RF(P0)).num;
    if (N.isZero()) continue;
    for (const v of [...N.vars(true)].filter((w) => !isAtom(w)).sort()) {
      const cs = N.coeffsIn(v);
      if (cs.length === 2 && cs[1].isConst()) {
        const rule = { v, expr: new RF(cs[0].neg().scale(Q.ONE.div(cs[1].constValue()))) };
        for (const r of rules) r.expr = r.expr.subst(rule.v, rule.expr);
        rules.push(rule);
        break;
      }
    }
  }
  let gb = null;
  return {
    eqs,
    ineqs,
    neqs,
    rules,
    apply,
    src: hyps,
    empty: !hyps.length,
    get gb() {
      if (!gb) gb = groebner(eqs);
      return gb;
    },
  };
}

export const NO_HYPS = buildHyps([]);

function freeVars(rf) {
  return [...rf.vars()].filter((v) => v !== "π" && v !== "e" && v !== "ⅈ");
}

/** 수치 검사: 무작위 값 여러 개에서 같은지 (증명이 아님) */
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

/** 일차 가정 e = a·v + b (a 는 숫자)로 v 를 차례로 없앰. 나머지가 0 이면 계수들 */
function linearElim(target, eqs) {
  let rem = target;
  const cofs = eqs.map(() => new Poly());
  for (let round = 0; round < 3; round++) {
    eqs.forEach((e, i) => {
      if (rem.isZero()) return;
      const v = [...e.vars(true)].sort((x, y) => (isAtom(x) - isAtom(y)) || (x < y ? -1 : 1)).find((w) => {
        const cs = e.coeffsIn(w);
        return cs.length === 2 && cs[1].isConst();
      });
      if (!v) return;
      const [b, aP] = e.coeffsIn(v);
      const a = aP.constValue();
      // rem 을 v 에 대해 e 로 나눔
      for (let guard = 0; guard < 200; guard++) {
        const k = rem.degreeIn(v);
        if (k === 0) break;
        const lead = rem.coeffsIn(v)[k];
        const q = lead.mul(Poly.var(v).pow(k - 1)).scale(Q.ONE.div(a));
        cofs[i] = cofs[i].add(q);
        rem = rem.sub(q.mul(e));
      }
    });
  }
  return rem.isZero() ? cofs : null;
}

/**
 * a = b 인가? 반환 { ok, how: "direct"|"hyp"|"numeric", cert, diff }
 * how 가 direct/hyp 이면 커널이 증명서를 확인한 것.
 */
export function checkEqual(a, b, H = NO_HYPS) {
  const d = a.sub(b);
  if (d.isZero()) {
    const cert = { type: "zero", poly: d.num };
    if (kernelCheck(cert)) return { ok: true, how: "direct", cert };
  }
  if (H.eqs.length) {
    // 1) x = … 꼴 가정으로 차례로 나누기 (빠르고 확실)
    const lin = linearElim(d.num, H.eqs);
    if (lin) {
      const cert = { type: "ideal", target: d.num, gens: H.eqs, cofs: lin };
      if (kernelCheck(cert)) return { ok: true, how: "hyp", cert };
    }
    // 2) Gröbner 기저
    let cofs = null;
    try {
      cofs = H.gb.member(d.num);
    } catch {
      cofs = null;
    }
    if (cofs) {
      const cert = { type: "ideal", target: d.num, gens: H.gb.gens, cofs };
      if (kernelCheck(cert)) return { ok: true, how: "hyp", cert };
    }
    return { ok: false, diff: H.apply(d) };
  }
  if (H.empty && numericallyZero(d)) return { ok: true, how: "numeric", diff: d };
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
        if (v.type !== "num") return { ...n, arg: red(v) };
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

// ---------- 0 이상임을 보이는 증명서 찾기 ----------
function monomialsUpTo(vars, d) {
  let out = [[]];
  for (let k = 1; k <= d; k++) {
    const next = [];
    const rec = (start, cur, left) => {
      if (!left) {
        next.push(cur);
        return;
      }
      for (let i = start; i < vars.length; i++) rec(i, [...cur, vars[i]], left - 1);
    };
    rec(0, [], k);
    out = out.concat(next);
  }
  // [변수 목록] -> Poly 단항식
  return out.map((vs) => {
    const m = new Map();
    for (const v of vs) m.set(v, (m.get(v) || 0) + 1);
    return { deg: vs.length, poly: Poly.fromTerms([{ m: [...m.entries()].sort((a, b) => (a[0] < b[0] ? -1 : 1)), c: Q.ONE }]) };
  });
}

/** 목표 다항식의 항 구조를 이용해 SOS 탐색에 유용한 제곱 바탕을 먼저 만듭니다.
 *  - 양의 완전제곱 단항식들의 쌍 차이
 *  - 음의 단항식의 두 인수 분해 p·q 에 대한 (p-q), (p+q)
 * 이 후보들을 일반적인 조합 후보보다 먼저 탐색해 작은 열 예산에서도 놓치지 않게 합니다.
 */
export function generateAuxiliaryLemmas(T, maxDegree = Math.floor(T.totalDegree() / 2)) {
  const out = [];
  const seen = new Set();
  const add = (p) => {
    if (p.isZero()) return;
    const key = [...p.terms.entries()]
      .sort(([a], [b]) => a.localeCompare(b))
      .map(([k, t]) => `${k}:${t.c.toString()}`)
      .join("|");
    if (seen.has(key)) return;
    seen.add(key);
    out.push({ deg: p.totalDegree(), poly: p });
  };
  const mono = (m) => Poly.fromTerms([{ m, c: Q.ONE }]);
  const roots = [];
  for (const { m, c } of T.terms.values()) {
    if (c.sign() <= 0 || m.some(([, e]) => e % 2 !== 0)) continue;
    const half = m.map(([v, e]) => [v, e / 2]).filter(([, e]) => e > 0);
    const p = mono(half);
    if (p.totalDegree() <= maxDegree) roots.push(p);
  }
  // 양의 제곱근 단항식끼리의 차와 합: 교차항을 상쇄하는 SOS 후보
  for (let i = 0; i < roots.length; i++) {
    for (let j = i + 1; j < roots.length; j++) {
      add(roots[i].sub(roots[j]));
      add(roots[i].add(roots[j]));
    }
  }
  // 음의 단항식 m 에 대해 m=pq 인 모든 균형 분할을 찾음
  for (const { m, c } of T.terms.values()) {
    if (c.sign() >= 0) continue;
    const splits = [];
    const rec = (i, left, right, dl, dr) => {
      if (i === m.length) {
        if (dl <= maxDegree && dr <= maxDegree) {
          splits.push([left, right]);
        }
        return;
      }
      const [v, e] = m[i];
      for (let k = 0; k <= e; k++) {
        const ndl = dl + k;
        const ndr = dr + e - k;
        if (ndl > maxDegree || ndr > maxDegree) continue;
        rec(i + 1, k ? [...left, [v, k]] : left, e - k ? [...right, [v, e - k]] : right, ndl, ndr);
      }
    };
    rec(0, [], [], 0, 0);
    for (const [a, b] of splits) {
      const pa = mono(a);
      const pb = mono(b);
      if (pa.equals(pb)) continue;
      add(pa.sub(pb));
      add(pa.add(pb));
    }
  }
  return out;
}

const colMap = (p) => {
  const m = new Map();
  for (const [k, t] of p.terms) m.set(k, t.c);
  return m;
};

/** 목표 T ≥ 0 (strict: > 0) 를 "0 이상인 항들의 합" 으로 쓰는 증명서를 선형계획법으로 찾습니다. */

/**
 * 일반 Gram 행렬 탐색.
 * f = zᵀQz 를 계수 일치 LP로 찾고, Q를 유리수 rank-one 합으로 인증합니다.
 * 대각/두 좌표 벡터의 정확한 PSD 분해를 사용합니다.
 */
export function gramSearch(T) {
  const vars = [...T.vars(true)].filter((v) => !isAtom(v)).sort();
  if (!vars.length || vars.length > 4 || T.totalDegree() > 8) return null;
  const half = Math.floor(T.totalDegree() / 2);
  const basis = monomialsUpTo(vars, half).map((m) => m.poly);
  if (!basis.length || basis.length > 40) return null;
  const cols = [];
  const vectors = [];
  const seen = new Set();
  const addVector = (entries) => {
    const vector = Array.from({ length: basis.length }, () => Q.ZERO);
    for (const [i, c] of entries) vector[i] = c;
    let poly = new Poly();
    for (let i = 0; i < basis.length; i++) {
      if (vector[i].isZero()) continue;
      for (let j = 0; j < basis.length; j++) {
        if (!vector[j].isZero()) poly = poly.add(basis[i].mul(basis[j]).scale(vector[i].mul(vector[j])));
      }
    }
    if (poly.isZero() || cols.length >= 1000) return;
    const key = [...poly.terms.entries()].sort(([a], [b]) => a.localeCompare(b))
      .map(([k, t]) => `${k}:${t.c.toString()}`).join("|");
    if (seen.has(key)) return;
    seen.add(key);
    cols.push(colMap(poly));
    vectors.push(vector);
  };
  for (let i = 0; i < basis.length; i++) addVector([[i, Q.ONE]]);
  for (let i = 0; i < basis.length; i++) for (let j = i + 1; j < basis.length; j++) {
    addVector([[i, Q.ONE], [j, Q.ONE]]);
    addVector([[i, Q.ONE], [j, Q.ONE.neg()]]);
  }
  const solution = feasible(cols, colMap(T));
  if (!solution) return null;
  const gram = Array.from({ length: basis.length }, () => Array.from({ length: basis.length }, () => Q.ZERO));
  const decomposition = [];
  solution.forEach((weight, k) => {
    if (weight.isZero()) return;
    const vector = vectors[k];
    decomposition.push({ weight, vector });
    for (let i = 0; i < basis.length; i++) for (let j = 0; j < basis.length; j++)
      if (!vector[i].isZero() && !vector[j].isZero())
        gram[i][j] = gram[i][j].add(weight.mul(vector[i]).mul(vector[j]));
  });
  const cert = { type: "gram", target: T, basis, gram, decomposition };
  return kernelCheck(cert) ? cert : null;
}

function psatzSearch(T, H, strict) {
  const vars = [...new Set([...T.vars(true), ...H.ineqs.flatMap((g) => [...g.poly.vars(true)]), ...H.eqs.flatMap((e) => [...e.vars(true)])])];
  if (vars.some((v) => isAtom(v) && ["root", "sin", "cos"].includes(atoms.get(v).fn)) || vars.length > 4) return null;
  vars.sort();
  const d = Math.max(T.totalDegree(), 1);
  if (d > 8) return null;
  const half = Math.floor(d / 2);
  const mons = monomialsUpTo(vars, half);
  // 목표 다항식에서 직접 유도한 바탕을 먼저 배치합니다.
  // 열 예산에 닿더라도 핵심 SOS 후보가 일반 단항식 조합에 밀려 잘리지 않습니다.
  const targeted = generateAuxiliaryLemmas(T, half);
  // Gram 행렬의 비대각 항을 명시적으로 탐색합니다.
  // p² + q² ± 2pq 는 (p ± q)² 이므로, 구조 유도 후보끼리의
  // 합·차를 먼저 만들면 단항식만 조합할 때 놓치던 SOS를 찾을 수 있습니다.
  const guided = targeted.filter((b) => b.deg > 0 && b.deg <= half).slice(0, 64);
  const guidedMix = [];
  const guidedSeen = new Set();
  const addGuided = (p) => {
    if (p.isZero() || p.totalDegree() > half || guidedMix.length >= 256) return;
    const key = [...p.terms.entries()].sort(([a], [b]) => a.localeCompare(b))
      .map(([k, t]) => `${k}:${t.c.toString()}`).join("|");
    if (guidedSeen.has(key)) return;
    guidedSeen.add(key);
    guidedMix.push({ deg: p.totalDegree(), poly: p });
  };
  for (let i = 0; i < guided.length && guidedMix.length < 256; i++) {
    for (let j = i + 1; j < guided.length && guidedMix.length < 256; j++) {
      if (Math.max(guided[i].deg, guided[j].deg) > half) continue;
      addGuided(guided[i].poly.add(guided[j].poly));
      addGuided(guided[i].poly.sub(guided[j].poly));
    }
  }
  const bases = [...guidedMix, ...targeted];
  for (const a of mons) if (a.deg >= 1) bases.push({ deg: a.deg, poly: a.poly });
  for (let i = 0; i < mons.length; i++)
    for (let j = i + 1; j < mons.length; j++) {
      const dg = Math.max(mons[i].deg, mons[j].deg);
      bases.push({ deg: dg, poly: mons[i].poly.sub(mons[j].poly) }, { deg: dg, poly: mons[i].poly.add(mons[j].poly) });
    }
  // 가정들의 곱
  const hp = [{ hyps: [], deg: 0, poly: Poly.const(1) }];
  H.ineqs.forEach((g, i) => {
    const dg = g.poly.totalDegree();
    if (dg <= d) hp.push({ hyps: [i], deg: dg, poly: g.poly });
  });
  for (let i = 0; i < H.ineqs.length; i++)
    for (let j = i; j < H.ineqs.length; j++) {
      const dg = H.ineqs[i].poly.totalDegree() + H.ineqs[j].poly.totalDegree();
      if (dg <= d) hp.push({ hyps: [i, j], deg: dg, poly: H.ineqs[i].poly.mul(H.ineqs[j].poly) });
    }
  const cols = [];
  const meta = [];
  const colKeys = new Set();
  // 정확한 계수 표준형으로 중복 열을 제거합니다. 중복 열은 Simplex의
  // 차원을 불필요하게 키우고 퇴화(pivot 반복)를 악화시킵니다.
  const addCol = (poly, m) => {
    if (poly.isZero() || cols.length >= 1500) return;
    const cm = colMap(poly);
    const key = [...cm.entries()].sort(([a], [b]) => a.localeCompare(b))
      .map(([k, c]) => `${k}:${c.toString()}`).join("|");
    if (colKeys.has(key)) return;
    colKeys.add(key);
    cols.push(cm);
    meta.push(m);
  };
  for (const h of hp) {
    addCol(h.poly, { sq: [], hyps: h.hyps });
    for (const b of bases) if (h.deg + 2 * b.deg <= d) addCol(h.poly.mul(b.poly).mul(b.poly), { sq: [b.poly], hyps: h.hyps });
  }
  // 두 제곱의 곱 (x⁴ + y⁴ ≥ x³y + xy³ 같은 경우)
  const lin = bases.filter((b) => b.deg === 1);
  if (d >= 4)
    for (let i = 0; i < lin.length; i++)
      for (let j = i; j < lin.length; j++) {
        const q = lin[i].poly.mul(lin[j].poly);
        addCol(q.mul(q), { sq: [lin[i].poly, lin[j].poly], hyps: [] });
      }
  // 목표식에서 유도한 저차 다항식 바탕끼리의 곱도 제곱 후보로 넣습니다.
  // 예: (ab-cd)^2, (a²-b²)^2 와 같은 구조를 놓치지 않습니다.
  if (d >= 4) {
    const products = guided.slice(0, 48);
    for (let i = 0; i < products.length && cols.length < 1500; i++)
      for (let j = i; j < products.length && cols.length < 1500; j++) {
        if (products[i].deg + products[j].deg > half) continue;
        const q = products[i].poly.mul(products[j].poly);
        addCol(q.mul(q), { sq: [products[i].poly, products[j].poly], hyps: [] });
      }
  }
  // 등식 가정 × 단항식 (부호 자유)
  H.eqs.forEach((e, i) => {
    const de = e.totalDegree();
    for (const mo of monomialsUpTo(vars, Math.max(0, d - de))) {
      const p = e.mul(mo.poly);
      addCol(p, { eq: i, m: mo.poly, sign: 1 });
      addCol(p.neg(), { eq: i, m: mo.poly, sign: -1 });
    }
  });
  const build = (x, extra) => {
    const terms = [];
    let cofs = H.eqs.map(() => new Poly());
    x.forEach((c, j) => {
      if (c.isZero()) return;
      const mt = meta[j];
      if (mt.eq !== undefined) cofs[mt.eq] = cofs[mt.eq].add(mt.m.scale(c.mul(new Q(BigInt(mt.sign)))));
      else terms.push({ c, sq: mt.sq, hyps: mt.hyps });
    });
    if (extra) terms.push(extra);
    return { type: "psatz", target: T, terms, ineqs: H.ineqs, gens: H.eqs, cofs, strict };
  };
  const x = feasible(cols, colMap(T));
  if (x) {
    const cert = build(x);
    if (kernelCheck(cert)) return cert;
  }
  if (!strict) return null;
  // 엄격한 부등식: 양수인 항 하나를 조금 떼어 놓고 다시 시도
  const strictCols = meta.map((m, j) => j).filter((j) => meta[j].sq && !meta[j].sq.length && meta[j].hyps.every((h) => H.ineqs[h].strict));
  for (const j of strictCols.slice(0, 6)) {
    for (const eps of [new Q(1n), new Q(1n, 10n), new Q(1n, 1000n)]) {
      const sub = new Map(colMap(T));
      for (const [k, v] of cols[j]) sub.set(k, (sub.get(k) || Q.ZERO).sub(v.mul(eps)));
      const y = feasible(cols, sub);
      if (y) {
        const cert = build(y, { c: eps, sq: [], hyps: meta[j].hyps });
        if (kernelCheck(cert)) return cert;
      }
    }
  }
  return null;
}

/** 이차식을 완전제곱의 합으로 (라그랑주 방법). 실패하면 null */
function sumOfSquares(P) {
  const parts = [];
  let rest = P;
  for (let guard = 0; guard < 10; guard++) {
    const vars = [...rest.vars(true)].filter((v) => !isAtom(v)).sort();
    if (!vars.length) break;
    if (rest.totalDegree() > 2) return null;
    const v = vars.find((w) => rest.degreeIn(w) === 2);
    if (!v) return null;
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

/** 증명서를 사람이 읽는 식으로 */
function certAst(cert, H, hypAsts) {
  let node = null;
  const add = (t) => (node = node ? { type: "bin", op: "+", left: node, right: t } : t);
  for (const t of cert.terms) {
    let f = null;
    const mul = (x) => (f = f ? { type: "bin", op: "*", left: f, right: x } : x);
    for (const h of t.hyps) mul({ type: "paren", arg: hypAsts ? hypAsts[h] : polyToAst(H.ineqs[h].poly) });
    for (const q of t.sq) mul({ type: "bin", op: "^", left: { type: "paren", arg: polyToAst(q) }, right: { type: "num", value: new Q(2n) } });
    if (!f) f = { type: "num", value: t.c };
    else if (!t.c.isOne()) f = { type: "bin", op: "*", left: { type: "num", value: t.c }, right: f };
    add(f);
  }
  return node || { type: "num", value: Q.ZERO };
}

/**
 * f ≥ 0 (strict 이면 > 0) 를 증명. 반환 { ok, cert, explain: [html] }
 */
export function proveNonneg(f, strict, H = NO_HYPS) {
  const explain = [];
  const sym = strict ? "&gt;" : "≥";
  let T;
  if (f.den.isConst()) T = f.num.scale(Q.ONE.div(f.den.constValue()));
  else {
    T = f.num.mul(f.den);
    explain.push(`분모의 제곱(항상 양수)을 곱해서 ${rfHtml(new RF(T))} ${sym} 0 을 보여요.`);
  }
  if (T.isConst()) {
    const s = T.constValue().sign();
    const ok = strict ? s > 0 : s >= 0;
    const cert = { type: "psatz", target: T, terms: ok && s > 0 ? [{ c: T.constValue(), sq: [], hyps: [] }] : [], ineqs: [], gens: [], cofs: [], strict };
    return ok && kernelCheck(cert) ? { ok, cert, explain: [`${rfHtml(new RF(T))} ${sym} 0`] } : { ok: false, explain };
  }
  // 1) (양수)·(제곱) 꼴
  const fz = factorPoly(T);
  if (!strict && fz.content.sign() > 0 && fz.factors.length && fz.factors.every((x) => x.mult % 2 === 0)) {
    const base = fz.factors.reduce((acc, x) => acc.mul(x.poly.pow(x.mult / 2)), Poly.const(1));
    const cert = { type: "psatz", target: T, terms: [{ c: fz.content, sq: [base], hyps: [] }], ineqs: [], gens: [], cofs: [], strict };
    if (kernelCheck(cert)) {
      explain.push(`인수분해하면 ${toHtml(factorAst(fz))} 이고, 제곱은 항상 0 이상이에요.`);
      return { ok: true, cert, explain };
    }
  }
  // 2) 완전제곱식의 합 (이차식)
  if (H.empty || !H.ineqs.length) {
    const sos = sumOfSquares(T);
    if (sos && sos.c.sign() >= 0 && (!strict || sos.c.sign() > 0)) {
      const terms = sos.parts.map((p) => ({ c: p.a, sq: [p.lin], hyps: [] }));
      if (!sos.c.isZero()) terms.push({ c: sos.c, sq: [], hyps: [] });
      const cert = { type: "psatz", target: T, terms, ineqs: [], gens: [], cofs: [], strict };
      if (kernelCheck(cert)) {
        explain.push(`완전제곱꼴로 바꾸면: ${toHtml(certAst(cert, H))}`);
        explain.push(sos.c.sign() > 0 ? `제곱은 0 이상이고 남은 상수가 양수라 항상 0보다 커요.` : "제곱(에 양수를 곱한 것)의 합은 항상 0 이상이에요.");
        return { ok: true, cert, explain };
      }
    }
  }
  // 3) 일반 Gram 행렬 기반 SOS (정확 유리수 PSD 분해)
  if (!strict && (H.empty || !H.ineqs.length)) {
    const gram = gramSearch(T);
    if (gram) {
      explain.push("일반 Gram 행렬 zᵀQz의 정확한 유리수 PSD 분해를 커널에서 검증했어요.");
      return { ok: true, cert: gram, explain };
    }
  }
  // 4) 선형계획법으로 "0 이상인 항들의 합" 찾기 (가정 포함)
  let cert = null;
  try {
    cert = psatzSearch(T, H, strict);
  } catch {
    cert = null;
  }
  if (cert) {
    const usesHyp = cert.terms.some((t) => t.hyps.length) || cert.cofs.some((c) => !c.isZero());
    explain.push(`${usesHyp ? "가정을 써서 " : ""}0 이상인 항들의 합으로 쓸 수 있어요: ${rfHtml(new RF(T))} = ${toHtml(certAst(cert, H))}${cert.cofs.some((c) => !c.isZero()) ? " + (등식 가정에서 0인 항)" : ""}`);
    if (usesHyp) explain.push("괄호 안의 가정 식들은 모두 0 이상이고, 제곱도 0 이상이에요.");
    return { ok: true, cert, explain };
  }
  // 5) 정확한 2변수 CAD: y-g(x) 형태의 그래프 부등식
  const cad = cadProveLinearNonnegative(T, strict, H);
  if (cad?.proved && kernelCheck(cad.certificate)) {
    explain.push("2변수 선형 그래프의 교차점을 기준으로 전체 실수 평면을 CAD 셀로 분해했어요.");
    explain.push("가정을 만족하는 모든 셀에서 목표식의 부호가 성립함을 커널이 재검증했어요.");
    return { ok: true, cert: cad.certificate, explain };
  }
  // 6) 일반 유리수 2변수 다항식: resultant projection + 대수적 섬유 CAD
  const fullCad = cadProve2DNonnegative(T, strict, H);
  if (fullCad?.proved && kernelCheck(fullCad.certificate)) {
    explain.push("resultant 투영과 대수적 근 격리를 사용해 전체 2차원 실수 평면을 부호 불변 CAD 셀로 분해했어요.");
    explain.push("가정을 만족하는 모든 셀에서 목표식의 부호가 성립하는지 검증 커널이 다시 확인했어요.");
    return { ok: true, cert: fullCad.certificate, explain };
  }
  return { ok: false, explain };
}

// ---------- 자동 증명: 부등식 ----------
/** 식 안의 |u| 원자들 */
function absAtoms(rf) {
  return [...rf.num.vars(true), ...rf.den.vars(true)].filter((v) => isAtom(v) && atoms.get(v).fn === "abs");
}

/** 절댓값이 있으면 부호로 경우를 나눠 D ≥ 0 (또는 > 0) 증명 */
export function proveNonnegCases(D, strict, H = NO_HYPS) {
  const abs = absAtoms(D);
  if (!abs.length) {
    const r = proveNonneg(D, strict, H);
    return { ok: r.ok, explain: r.explain, certs: r.cert ? [r.cert] : [] };
  }
  const sym = strict ? "&gt;" : "≥";
  const explain = [];
  if (abs.length > 3) return { ok: false, explain: ["절댓값이 너무 많아서 경우를 나누지 못했어요."] };
  explain.push(`절댓값 안의 부호에 따라 ${1 << abs.length}가지 경우로 나눠요.`);
  const certs = [];
  for (let mask = 0; mask < 1 << abs.length; mask++) {
    let Dk = D;
    const extra = [];
    const desc = [];
    abs.forEach((a, i) => {
      const u = atoms.get(a).arg;
      const pos = !(mask & (1 << i));
      Dk = Dk.subst(a, pos ? u : u.neg());
      extra.push({ left: u, right: RF.const(0), op: pos ? "≥" : "≤" });
      desc.push(`${rfHtml(u)} ${pos ? "≥" : "&lt;"} 0`);
    });
    const Hk = buildHyps([...(H.src || []), ...extra]);
    const r = proveNonneg(Dk, strict, Hk);
    if (!r.ok) {
      explain.push(`경우 ${desc.join(", ")}: 증명하지 못했어요.`);
      return { ok: false, explain };
    }
    explain.push(`경우 ${desc.join(", ")}: ${rfHtml(Dk)} ${sym} 0 ✓`);
    certs.push(r.cert);
  }
  return { ok: true, explain, certs };
}

/**
 * op: <, >, ≤, ≥. 반환 { ok, steps: [html], counterexample?, unknown?, cert? }
 */
export function autoProveIneq(leftAst, op, rightAst, scope, H = NO_HYPS) {
  const L = toAlg(leftAst, scope);
  const R = toAlg(rightAst, scope);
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
  const fail = () => {
    const ce = H.empty
      ? findCounterexample(vars, (vals) => {
          const a = evalNum(leftAst, scope, vals);
          const b = evalNum(rightAst, scope, vals);
          if (!isFinite(a) || !isFinite(b)) throw new Error("skip");
          const eps = 1e-12;
          return { "<": a < b - eps, ">": a > b + eps, "≤": a <= b + eps, "≥": a >= b - eps }[op];
        })
      : null;
    if (ce) return { ok: false, steps, counterexample: ce, ceLeft: evalNum(leftAst, scope, ce), ceRight: evalNum(rightAst, scope, ce) };
    return { ok: false, unknown: true, steps };
  };
  // 절댓값이 있으면 경우를 나눔
  if (absAtoms(D).length) {
    const r = proveNonnegCases(D, strict, H);
    steps.push(...r.explain);
    if (!r.ok) return fail();
    steps.push(`모든 경우에서 성립하므로 ${toHtml(bigAst)} ${sym} ${toHtml(smallAst)} ∎`);
    return { ok: true, steps, certs: r.certs };
  }
  const r = proveNonneg(D, strict, H);
  steps.push(...r.explain);
  if (r.ok) {
    steps.push(`따라서 ${toHtml(bigAst)} ${sym} ${toHtml(smallAst)} ∎`);
    return { ok: true, steps, cert: r.cert };
  }
  // 초월함수의 기본 성질(−1 ≤ sin ≤ 1, eᵘ ≥ 1 + u, √ ≥ 0, ln u ≤ u − 1 …)을 가정으로 더해서 다시
  const lem = atomLemmas(D);
  if (lem.length) {
    let r2 = null;
    try {
      const ab = abstractAtoms(D, [...(H.src || []), ...lem.map((l) => l.h)]);
      r2 = proveNonneg(ab.D, strict, buildHyps(ab.hyps));
    } catch (e) {
      if (/오래 걸려서/.test(e.message)) throw e;
      r2 = null;
    }
    if (r2 && r2.ok) {
      steps.length = Math.max(0, steps.length - r.explain.length);
      steps.push(`기본 성질 ${lem.map((l) => l.html).join(", ")} 을 써요. (아래 ⟨…⟩ 는 그 식을 한 덩어리의 문자로 본 거예요.)`);
      steps.push(...r2.explain);
      steps.push(`따라서 ${toHtml(bigAst)} ${sym} ${toHtml(smallAst)} ∎`);
      return { ok: true, steps, cert: r2.cert, lemmas: lem.map((l) => l.html) };
    }
  }
  // 문자가 하나뿐이면: 가정을 만족하면서 목표가 거짓인 곳이 있는지 정확한 부호표(Sturm)로 확인
  if (vars.length === 1) {
    const v = vars[0];
    const hypCons = (H.src || []).map((h) => ({ d: h.left.sub(h.right), op: h.op || "=" }));
    if (hypCons.every((c) => freeVars(c.d).every((w) => w === v))) {
      let ex = null;
      try {
        ex = exactIneq([...hypCons, { d: D, op: strict ? "≤" : "<" }], v);
      } catch (e) {
        if (/오래 걸려서/.test(e.message)) throw e;
        ex = null;
      }
      if (ex && ex.cert) {
        const bad = ex.pieces.find((p) => p.truth);
        steps.length = Math.max(0, steps.length - r.explain.length);
        if (!bad) {
          steps.push(`${toHtml({ type: "var", name: v })} 하나뿐인 식이라 ${rfHtml(D)} 의 부호표를 정확히 만들었어요 (Sturm 수열로 근을 유리수 구간에 가둠, 커널 재검증).`);
          if (ex.roots.length) steps.push(`부호가 바뀔 수 있는 점: ${ex.roots.map((x) => (x.value ? rfHtml(x.value) : "≈ " + fmtNum(x.approx))).join(", ")}`);
          steps.push(`${hypCons.length ? "가정을 만족하는 " : "정의되는 "}모든 구간과 점에서 ${rfHtml(D)} ${sym} 0 이에요.`);
          steps.push(`따라서 ${toHtml(bigAst)} ${sym} ${toHtml(smallAst)} ∎`);
          return { ok: true, steps, sturm: true };
        }
        const xv = bad.kind === "cell" ? bad.sample.toNumber() : bad.root.approx;
        const ce = { [v]: bad.kind === "cell" ? bad.sample.toNumber() : xv };
        let cl = NaN;
        let cr = NaN;
        try {
          cl = evalNum(leftAst, scope, ce);
          cr = evalNum(rightAst, scope, ce);
        } catch {
          /* 표시만 */
        }
        steps.push(`부호표를 정확히 만들어 보니 ${toHtml({ type: "var", name: v })} = ${bad.kind === "cell" ? bad.sample.toString() : bad.root.value ? rfHtml(bad.root.value) : "≈ " + fmtNum(xv)} 에서 성립하지 않아요.`);
        return { ok: false, steps, counterexample: ce, ceLeft: cl, ceRight: cr };
      }
    }
  }
  return fail();
}

/** 원자를 보통 문자로 바꿔서 (증명 탐색이 원자의 제곱·곱도 쓸 수 있게) 원자 사이의 관계식을 등식 가정으로 */
function abstractAtoms(D, hyps) {
  const names = new Map();
  const extra = [];
  const nameOf = (w) => {
    if (names.has(w)) return names.get(w);
    const at = atoms.get(w);
    const nm = "⟨" + rfText(RF.var(w)) + "⟩";
    names.set(w, nm);
    if (at.fn === "sin" || at.fn === "cos") {
      const p = at.partner;
      if (p && !names.has(p)) nameOf(p);
      if (p && at.fn === "sin") extra.push({ s: nm, c: names.get(p) });
    }
    return nm;
  };
  const conv = (rf) => {
    let out = rf;
    for (let k = 0; k < 4; k++) {
      const ws = [...out.num.vars(true), ...out.den.vars(true)].filter(isAtom);
      if (!ws.length) break;
      for (const w of ws) out = out.subst(w, RF.var(nameOf(w)));
    }
    return out;
  };
  const D2 = conv(D);
  const hyps2 = hyps.map((h) => ({ ...h, left: conv(h.left), right: conv(h.right) }));
  for (const [w, nm] of [...names]) {
    const at = atoms.get(w);
    if (at.fn === "root") hyps2.push({ left: RF.var(nm).pow(at.n), right: conv(at.arg), op: "=" });
    if (at.fn === "abs" && at.arg.isPoly()) hyps2.push({ left: RF.var(nm).pow(2), right: conv(at.arg).pow(2), op: "=" });
  }
  for (const { s: sn, c } of extra) if (c) hyps2.push({ left: RF.var(sn).pow(2).add(RF.var(c).pow(2)), right: RF.const(1), op: "=" });
  return { D: D2, hyps: hyps2 };
}

/** 원자(sin, eˣ, √, |u|, ln)의 기본 부등식 */
function atomLemmas(D) {
  const out = [];
  const seen = new Set();
  const one = RF.const(1);
  for (const w of [...D.num.vars(true), ...D.den.vars(true)]) {
    if (!isAtom(w) || seen.has(w)) continue;
    seen.add(w);
    const at = atoms.get(w);
    const A = RF.var(w);
    const add = (left, op, right) => out.push({ h: { left, right, op }, html: `${rfHtml(left)} ${op === ">" ? "&gt;" : op} ${rfHtml(right)}` });
    switch (at.fn) {
      case "sin":
      case "cos":
        add(A, "≤", one);
        add(A, "≥", one.neg());
        break;
      case "exp": {
        add(A, ">", RF.const(0));
        if (at.base === "e") add(A, "≥", one.add(at.arg));
        break;
      }
      case "root":
        if (at.n % 2 === 0) add(A, "≥", RF.const(0));
        break;
      case "abs":
        add(A, "≥", RF.const(0));
        add(A, "≥", at.arg);
        add(A, "≥", at.arg.neg());
        break;
      case "ln":
        if (!at.arg.isConst()) add(A, "≤", at.arg.sub(one));
        break;
    }
  }
  return out.slice(0, 8);
}

export { rfHtml };
