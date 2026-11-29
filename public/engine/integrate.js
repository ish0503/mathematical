// 적분과 극한.
// 부정적분은 "찾은 F 를 다시 미분하면 원래 식이 되는지" 를 커널로 확인한 뒤에만 답으로 내놓습니다.
import { Q, MathError } from "./rational.js";
import { Poly, RF, atoms, isAtom, makeAtom, rootRF, toCoeffArray, fromCoeffArray, divArr, trimArr, gcdArr } from "./poly.js";
const POLY = { gcdArr };
import { rfToAst, rfText, rfHtml, toHtml } from "./printer.js";
import { toAlg, makeScope, derivRF } from "./algebra.js";
import { factorPoly } from "./solve.js";
import { lnAtom } from "./transc.js";
import { checkEqual, substAst } from "./prove.js";

const T = "ţ"; // 치환용 임시 문자
const labelOfPoly = (p) => rfText(new RF(p));

/** rf 가 v 에 의존하는지 (원자 안까지) */
export function dep(rf, v) {
  const seen = (P) => {
    for (const w of P.vars(true)) {
      if (w === v) return true;
      if (isAtom(w) && dep(atoms.get(w).arg, v)) return true;
    }
    return false;
  };
  return seen(rf.num) || seen(rf.den);
}

/** AST 를 거쳐 문자 name 에 value 를 대입하고 다시 표준형으로 (원자 안까지 대입됨) */
export function substRF(rf, name, value, scope = makeScope()) {
  const ast = substAst(rfToAst(rf), new Map([[name, { type: "paren", arg: rfToAst(value) }]]));
  return toAlg(ast, { ...scope, conds: new Map(), subst: new Map(scope.subst || []) });
}

const C = (q) => RF.const(Q.of(q));
const X = (v) => RF.var(v);

function fail(msg) {
  throw new MathError(msg || "이 식의 부정적분은 아직 찾지 못해요.", "다항식, 분수식, sin·cos, eˣ, ln, √(일차식) 과 그 곱(부분적분), 합성함수(치환적분) 꼴을 다룰 수 있어요.");
}

// ---------- 분수식: 부분분수 ----------
function solveLinear(A, b) {
  // 정확한 가우스 소거. A: Q[][], b: Q[]
  const n = A.length;
  const M = A.map((row, i) => [...row, b[i]]);
  for (let c = 0; c < n; c++) {
    let p = M.findIndex((r, i) => i >= c && !r[c].isZero());
    if (p < 0) fail("부분분수 분해에 실패했어요.");
    [M[c], M[p]] = [M[p], M[c]];
    const inv = Q.ONE.div(M[c][c]);
    M[c] = M[c].map((x) => x.mul(inv));
    for (let i = 0; i < n; i++) {
      if (i === c || M[i][c].isZero()) continue;
      const k = M[i][c];
      M[i] = M[i].map((x, j) => x.sub(k.mul(M[c][j])));
    }
  }
  return M.map((r) => r[n]);
}

const arrOf = (P, v) => {
  const a = toCoeffArray(P, v);
  if (a.some((c) => c === null)) return null;
  return trimArr(a);
};
const mulArr = (a, b) => {
  const out = Array.from({ length: a.length + b.length - 1 }, () => Q.ZERO);
  a.forEach((x, i) => b.forEach((y, j) => (out[i + j] = out[i + j].add(x.mul(y)))));
  return out;
};
const powArr = (a, k) => {
  let r = [Q.ONE];
  for (let i = 0; i < k; i++) r = mulArr(r, a);
  return r;
};

const derivArr = (a) => trimArr(a.slice(1).map((c, i) => c.mul(new Q(i + 1))));
const monic = (a) => a.map((c) => c.div(a[a.length - 1]));
/** 3차 이상 인수: 제곱 인수 분리(Yun), 짝수 차수만 있으면 x² = u 로 놓고 이차식 두 개로 */
function splitHigher(arr) {
  const out = [];
  // Yun
  const { gcdArr } = POLY;
  let a = monic(arr);
  let b = gcdArr(a, derivArr(a));
  let mult = 1;
  let c = b.length > 1 ? divArr(a, b)[0] : a;
  let d = b.length > 1 ? divArr(b, [Q.ONE]) [0] : [Q.ONE];
  if (b.length <= 1) return splitBiquad(a).map((g) => ({ arr: g, mult: 1 }));
  // 반복: a = Π c_i^i
  let rest = b;
  let cur = c;
  while (cur.length > 1) {
    const y = gcdArr(cur, rest);
    const part = divArr(cur, y)[0];
    if (part.length > 1) for (const g of splitBiquad(monic(part))) out.push({ arr: g, mult });
    cur = y;
    rest = divArr(rest, y)[0];
    mult++;
    if (mult > 20) break;
  }
  void d;
  return out;
}
function splitBiquad(a) {
  if (a.length - 1 <= 2) return [a];
  const even = a.every((c, i) => i % 2 === 0 || c.isZero());
  if (a.length - 1 === 4 && even) {
    // x⁴ + p x² + q = (x² − r1)(x² − r2), r 는 유리수일 때
    const [q, , p] = a;
    const D = p.mul(p).sub(new Q(4).mul(q));
    if (D.sign() >= 0) {
      const sq = isqrtQ(D);
      if (sq) {
        const r1 = p.neg().add(sq).div(new Q(2));
        const r2 = p.neg().sub(sq).div(new Q(2));
        return [[r1.neg(), Q.ZERO, Q.ONE], [r2.neg(), Q.ZERO, Q.ONE]];
      }
    }
  }
  fail("분모를 일차식·이차식으로 인수분해하지 못해서 아직 적분하지 못해요.");
}
function isqrtQ(q) {
  const f = (n) => {
    if (n < 0n) return null;
    let x = BigInt(Math.floor(Math.sqrt(Number(n))));
    while (x * x > n) x--;
    while ((x + 1n) * (x + 1n) <= n) x++;
    return x * x === n ? x : null;
  };
  const a = f(q.n);
  const b = f(q.d);
  return a !== null && b !== null ? new Q(a, b) : null;
}

function atanRF(arg) {
  if (arg.isZero()) return C(0);
  return RF.var(makeAtom("atan", arg, rfText(arg)));
}
const lnAbs = (P) => lnAtom(P, true);

/** ∫ N/D dx (N, D 는 v 만 있는 유리계수 다항식) */
function integrateRational(f, v, steps) {
  const N = arrOf(f.num, v);
  const D = arrOf(f.den, v);
  if (!N || !D) return null;
  let out = C(0);
  const [q, r] = divArr(N, D);
  if (q.length) {
    const Qp = new RF(fromCoeffArray(q, v));
    steps.push(`나눗셈으로 다항식 부분 ${rfHtml(Qp)} 를 떼어 내요.`);
    out = out.add(integratePolyTerms(Qp, v));
  }
  if (!r.length) return out;
  const fz = factorPoly(f.den);
  const content = fz.content;
  let factors = [];
  for (const x of fz.factors) {
    const arr = arrOf(x.poly, v);
    if (!arr || arr.length - 1 <= 2) {
      factors.push({ arr, poly: x.poly, mult: x.mult });
      continue;
    }
    for (const g of splitHigher(arr)) factors.push({ arr: g.arr, poly: fromCoeffArray(g.arr, v), mult: g.mult * x.mult });
  }
  // 같은 인수 합치기
  const merged = new Map();
  for (const F of factors) {
    const key = F.arr ? F.arr.map(String).join(",") : Math.random();
    if (merged.has(key)) merged.get(key).mult += F.mult;
    else merged.set(key, { ...F });
  }
  factors = [...merged.values()];
  if (factors.some((x) => !x.arr || x.arr.length - 1 > 2)) fail("분모를 일차식·이차식으로 인수분해하지 못해서 아직 적분하지 못해요.");
  // 미지수: 각 인수 f_i, 거듭제곱 j 마다 deg f_i 개
  const Darr = D.map((c) => c.div(content));
  const unknowns = [];
  const cols = [];
  for (const F of factors) {
    const d = F.arr.length - 1;
    for (let j = 1; j <= F.mult; j++) {
      const [co] = divArr(Darr, powArr(F.arr, j));
      for (let t = 0; t < d; t++) {
        unknowns.push({ F, j, t });
        cols.push(mulArr(co, t ? [Q.ZERO, Q.ONE] : [Q.ONE]));
      }
    }
  }
  const n = unknowns.length;
  const rr = r.map((c) => c.div(content));
  const A = Array.from({ length: n }, (_, i) => cols.map((col) => col[i] || Q.ZERO));
  const b = Array.from({ length: n }, (_, i) => rr[i] || Q.ZERO);
  const sol = solveLinear(A, b);
  const pieces = [];
  const groups = new Map();
  unknowns.forEach((u, i) => {
    const key = factors.indexOf(u.F) + ":" + u.j;
    if (!groups.has(key)) groups.set(key, { F: u.F, j: u.j, c: [Q.ZERO, Q.ZERO] });
    groups.get(key).c[u.t] = sol[i];
  });
  for (const { F, j, c } of groups.values()) {
    const numP = new RF(fromCoeffArray(trimArr(c), v));
    if (numP.isZero()) continue;
    const fp = new RF(F.poly);
    pieces.push(numP.div(fp.pow(j)));
    out = out.add(integrateFactorPiece(F, j, c, v));
  }
  if (pieces.length > 1 || factors.length > 1 || (factors[0] && factors[0].mult > 1))
    steps.push(`부분분수로 나누면: ${pieces.map((p) => rfHtml(p)).join(" + ").replace(/\+ −/g, "− ")}`);
  return out;
}

function integrateFactorPiece(F, j, c, v) {
  const x = X(v);
  if (F.arr.length === 2) {
    // A/(αx+β)^j
    const [, alpha] = F.arr;
    const A = c[0];
    const fp = new RF(F.poly);
    if (j === 1) return lnAbs(F.poly).mul(C(A.div(alpha)));
    return C(A.neg().div(alpha.mul(new Q(j - 1)))).div(fp.pow(j - 1));
  }
  // (Bx + Cc)/(αx² + βx + γ)^j
  const [gamma, beta, alpha] = F.arr;
  const B = c[1] || Q.ZERO;
  const Cc = c[0] || Q.ZERO;
  const fp = new RF(F.poly);
  let out = C(0);
  const k1 = B.div(alpha.mul(new Q(2))); // B/(2α) · f'
  if (!k1.isZero()) {
    if (j === 1) {
      const disc = beta.mul(beta).sub(new Q(4).mul(alpha).mul(gamma));
      const P = alpha.sign() < 0 ? F.poly.neg() : F.poly;
      out = out.add((disc.sign() < 0 ? lnAtom(P) : lnAbs(P)).mul(C(k1)));
    } else out = out.add(C(k1.neg().div(new Q(j - 1))).div(fp.pow(j - 1)));
  }
  const K = Cc.sub(B.mul(beta).div(alpha.mul(new Q(2))));
  if (K.isZero()) return out;
  // f = α((x + β/2α)² + Δ)
  const h = beta.div(alpha.mul(new Q(2)));
  const Delta = gamma.div(alpha).sub(h.mul(h));
  const t = x.add(C(h));
  const scale = K.div(alpha.pow(j));
  if (Delta.sign() > 0) {
    const sq = rootRF(2, C(Delta), labelOfPoly);
    let J = atanRF(t.div(sq)).div(sq); // J_1
    for (let m = 2; m <= j; m++) {
      const base = t.mul(t).add(C(Delta));
      J = t.div(C(Delta.mul(new Q(2 * (m - 1)))).mul(base.pow(m - 1))).add(J.mul(C(new Q(2 * m - 3).div(Delta.mul(new Q(2 * (m - 1)))))));
    }
    return out.add(J.mul(C(scale)));
  }
  if (j > 1) fail();
  // t² − E, E > 0 : (1/2√E)(ln|t−√E| − ln|t+√E|)
  const E = Delta.neg();
  const sq = rootRF(2, C(E), labelOfPoly);
  const l1 = lnAbs(t.sub(sq).num);
  const l2 = lnAbs(t.add(sq).num);
  return out.add(l1.sub(l2).div(sq.mul(C(2))).mul(C(scale)));
}

// ---------- 항별 적분 ----------
function integratePolyTerms(P, v) {
  // v 에 대한 다항식 (계수는 v 와 무관)
  let out = C(0);
  for (const { m, c } of P.num.terms.values()) {
    const e = m.find(([w]) => w === v)?.[1] ?? 0;
    const rest = m.filter(([w]) => w !== v);
    out = out.add(new RF(Poly.fromTerms([{ m: [...rest, [v, e + 1]].sort((a, b) => (a[0] < b[0] ? -1 : 1)), c: c.div(new Q(e + 1)) }])));
  }
  return out.div(new RF(P.den));
}

/** 단항식 c·Π w^e (e 는 음수 가능) → { c, xk, depAtoms: [[name, e]], free: RF } */
function splitTerm(m, c, v) {
  let xk = 0;
  const dA = [];
  let free = RF.const(c);
  for (const [w, e] of m) {
    if (w === v) xk += e;
    else if (isAtom(w) && dep(atoms.get(w).arg, v)) dA.push([w, e]);
    else free = free.mul(RF.var(w).pow(e));
  }
  return { xk, dA, free };
}

function linRate(arg, v) {
  // arg 가 a·v (+ v 와 무관한 상수) 꼴이면 a (RF), 아니면 null
  if (!arg.isPoly()) return null;
  const cs = arg.num.coeffsIn(v);
  if (cs.length !== 2) return null;
  const a = new RF(cs[1]).div(new RF(arg.den));
  if (dep(a, v)) return null;
  if (dep(new RF(cs[0]), v)) return null;
  return a;
}

function lnBase(b) {
  return b === "e" ? C(1) : lnAtom(Poly.const(new Q(b)));
}

/** v 에 의존하는 원자들의 곱 M(지수 포함)의 원시함수 (x^0 일 때). 못 하면 null */
function antiM(dA, v) {
  const exps = dA.filter(([w]) => atoms.get(w).fn === "exp");
  const trigs = dA.filter(([w]) => ["sin", "cos"].includes(atoms.get(w).fn));
  const others = dA.filter(([w]) => !["exp", "sin", "cos"].includes(atoms.get(w).fn));
  // 지수: 모든 exp 원자의 인수가 일차 → e^{r x}
  let rate = C(0);
  let E = C(1);
  for (const [w, e] of exps) {
    const at = atoms.get(w);
    const a = linRate(at.arg, v);
    if (!a) return null;
    rate = rate.add(a.mul(lnBase(at.base)).mul(C(e)));
    E = E.mul(RF.var(w).pow(e));
  }
  if (others.length) {
    if (exps.length || trigs.length || others.length > 1) return null;
    const [w, e] = others[0];
    const at = atoms.get(w);
    if (at.fn === "tan" && e === 1) {
      const a = linRate(at.arg, v);
      if (!a) return null;
      const lc = toAlg({ type: "call", name: "ln", args: [{ type: "call", name: "abs", args: [{ type: "call", name: "cos", args: [rfToAst(at.arg)] }] }] }, makeScope());
      return lc.neg().div(a);
    }
    if (at.fn === "root" && at.n === 2 && e === -1 && at.arg.isPoly()) {
      const qa = arrOf(at.arg.num, v);
      if (qa && qa.length === 3) {
        const dd = at.arg.den.constValue();
        const [g0, b1, a2] = qa.map((q) => q.div(dd));
        const h = b1.div(a2.mul(new Q(2)));
        const Delta = g0.div(a2).sub(h.mul(h));
        const t = X(v).add(C(h));
        if (a2.sign() < 0 && Delta.sign() < 0) {
          const K = rootRF(2, C(Delta.neg()), labelOfPoly);
          const arg = t.div(K);
          return RF.var(makeAtom("asin", arg, rfText(arg))).div(rootRF(2, C(a2.neg()), labelOfPoly));
        }
        if (a2.sign() > 0) {
          const sa = rootRF(2, C(a2), labelOfPoly);
          return lnAbs(t.add(RF.var(w).div(sa)).num).div(sa);
        }
      }
    }
    if (at.fn !== "root" || e === 0) return null;
    const a = linRate(at.arg, v);
    if (!a) return null;
    // ∫ u^{e/n} dx = u^{e/n} · u / (a (e/n + 1))
    const p = new Q(e, at.n).add(Q.ONE);
    if (p.isZero()) return lnAbs(at.arg.num).div(a);
    return RF.var(w).pow(e).mul(at.arg).div(a.mul(C(p)));
  }
  // 삼각: 같은 기본 각, s^{0,1} c^n
  let s = 0;
  let cn = 0;
  let sName = null;
  let cName = null;
  let b = null;
  for (const [w, e] of trigs) {
    const at = atoms.get(w);
    const a = linRate(at.arg, v);
    if (!a || (b && rfText(a) !== rfText(b))) return null;
    b = a;
    if (at.fn === "sin") {
      s += e;
      sName = w;
      cName = at.partner;
    } else {
      cn += e;
      cName = w;
      sName = at.partner;
    }
  }
  if (!trigs.length) {
    if (rate.isZero()) return null;
    return E.div(rate);
  }
  const S = RF.var(sName);
  const Cs = RF.var(cName);
  if (exps.length) {
    if (rate.isZero() || s < 0 || cn < 0) return null;
    return expTrigAnsatz(E, rate, b, S, Cs, s, cn, v);
  }
  if (s === 1) {
    // ∫ s·cⁿ = −cⁿ⁺¹/((n+1)b),  n = −1 이면 −ln|c|/b
    if (cn === -1) return lnAbs(Cs.num).neg().div(b);
    return Cs.pow(cn + 1).neg().div(b.mul(C(cn + 1)));
  }
  if (s === 0) {
    // ∫ cⁿ: 축소 공식 (음수 지수도)
    const cosPow = (n) => {
      if (n === 0) return X(v);
      if (n === 1) return S.div(b);
      if (n === -1) return lnAbs(S.add(C(1)).num).sub(lnAbs(Cs.num)).div(b);
      if (n === -2) return S.div(Cs.mul(b));
      if (n > 0) return S.mul(Cs.pow(n - 1)).div(b.mul(C(n))).add(cosPow(n - 2).mul(C(new Q(n - 1, n))));
      const m = -n;
      return S.div(Cs.pow(m - 1).mul(b).mul(C(m - 1))).add(cosPow(n + 2).mul(C(new Q(m - 2, m - 1))));
    };
    return cosPow(cn);
  }
  if (cn === 0 && s === -1) return lnAbs(C(1).sub(Cs).num).sub(lnAbs(S.num)).div(b);
  if (cn === 0 && s === -2) return Cs.neg().div(S.mul(b));
  return null;
}

/** ∫ e^{rx}·sᵃcⁿ : F = e^{rx}·P(s, c) 로 놓고 (rP + P′) = sᵃcⁿ 이 되도록 계수를 맞춤 */
function expTrigAnsatz(E, rate, b, S, Cs, a, n, v) {
  if (!rate.isConst() || !b.isConst()) return null;
  const N = a + n;
  const basis = [];
  for (let j = 0; j <= N; j++) basis.push(Cs.pow(j));
  for (let j = 0; j < N; j++) basis.push(S.mul(Cs.pow(j)));
  const target = S.pow(a).mul(Cs.pow(n));
  const coefMap = (rf) => {
    const mp = new Map();
    for (const { m, c } of rf.num.terms.values()) mp.set(m.map(([w, e]) => w + "^" + e).join("*"), c.div(rf.den.constValue()));
    return mp;
  };
  const cols = basis.map((B) => coefMap(B.mul(rate).add(derivRF(B, v))));
  const rhs = coefMap(target);
  const keys = [...new Set([...cols.flatMap((c) => [...c.keys()]), ...rhs.keys()])];
  const A = keys.map((k) => cols.map((c) => c.get(k) || Q.ZERO));
  const bb = keys.map((k) => rhs.get(k) || Q.ZERO);
  const sol = solveRect(A, bb);
  if (!sol) return null;
  let P = C(0);
  sol.forEach((q, i) => (P = P.add(basis[i].mul(C(q)))));
  return E.mul(P);
}

/** 직사각형 연립일차방정식 (해가 있으면 하나) */
function solveRect(A, b) {
  const rows = A.length;
  const cols = rows ? A[0].length : 0;
  const M = A.map((r, i) => [...r, b[i]]);
  const piv = [];
  let r = 0;
  for (let c = 0; c < cols && r < rows; c++) {
    const p = M.findIndex((row, i) => i >= r && !row[c].isZero());
    if (p < 0) continue;
    [M[r], M[p]] = [M[p], M[r]];
    const inv = Q.ONE.div(M[r][c]);
    M[r] = M[r].map((x) => x.mul(inv));
    for (let i = 0; i < rows; i++) {
      if (i === r || M[i][c].isZero()) continue;
      const k = M[i][c];
      M[i] = M[i].map((x, j) => x.sub(k.mul(M[r][j])));
    }
    piv.push(c);
    r++;
  }
  for (let i = r; i < rows; i++) if (!M[i][cols].isZero()) return null;
  const x = Array.from({ length: cols }, () => Q.ZERO);
  piv.forEach((c, i) => (x[c] = M[i][cols]));
  return x;
}

const INVERSE = ["ln", "lnabs", "atan", "asin", "acos"];

function integrateTerm(m, c, v, depth) {
  const { xk, dA, free } = splitTerm(m, c, v);
  const x = X(v);
  if (!dA.length) {
    if (xk === -1) return lnAbs(Poly.var(v)).mul(free);
    return x.pow(xk + 1).mul(free).div(C(xk + 1));
  }
  if (xk < 0) return null;
  // 역함수류(ln, atan…)가 하나 있으면 부분적분: ∫ xᵏ·A = xᵏ⁺¹/(k+1)·A − ∫ xᵏ⁺¹/(k+1)·A′
  if (dA.length === 1 && INVERSE.includes(atoms.get(dA[0][0]).fn) && dA[0][1] >= 1) {
    const [w, e] = dA[0];
    const A = RF.var(w);
    const G = x.pow(xk + 1).div(C(xk + 1));
    const rest = G.mul(C(e)).mul(A.pow(e - 1)).mul(derivRF(A, v));
    return G.mul(A.pow(e)).sub(integrate(rest, v, [], depth + 1)).mul(free);
  }
  // 루트(일차식): x = (u − b)/a 로 바꿔 R 의 거듭제곱으로
  if (dA.length === 1 && atoms.get(dA[0][0]).fn === "root" && xk > 0) {
    const [w, e] = dA[0];
    const at = atoms.get(w);
    const a = linRate(at.arg, v);
    if (!a) return null;
    const bb = at.arg.sub(a.mul(x));
    const R = RF.var(w);
    // x = (R^n − b)/a
    const xs = R.pow(at.n).sub(bb).div(a);
    let out = C(0);
    // xs^k 를 R 의 거듭제곱 합으로 전개 (R^n 은 자동으로 u 로 줄지 않게 임시 문자 사용)
    const Tn = X(T).pow(at.n).sub(bb).div(a);
    const expanded = Tn.pow(xk);
    for (const t of expanded.num.terms.values()) {
      const k = t.m.find(([z]) => z === T)?.[1] ?? 0;
      const coef = new RF(Poly.fromTerms([{ m: t.m.filter(([z]) => z !== T), c: t.c }])).div(new RF(expanded.den));
      const p = new Q(k + e, at.n).add(Q.ONE);
      if (p.isZero()) out = out.add(lnAbs(at.arg.num).mul(coef).div(a));
      else out = out.add(R.pow(k + e).mul(at.arg).mul(coef).div(a.mul(C(p))));
    }
    void xs;
    return out.mul(free);
  }
  const G = antiM(dA, v);
  if (!G) return null;
  const M = dA.reduce((acc, [w, e]) => acc.mul(RF.var(w).pow(e)), C(1));
  if (xk === 0) return G.mul(free);
  // 부분적분: ∫ xᵏ M = xᵏ G − k ∫ xᵏ⁻¹ G
  void M;
  const inner = x.pow(xk - 1).mul(G).mul(C(xk));
  return x.pow(xk).mul(G).sub(integrate(inner, v, [], depth + 1)).mul(free);
}

/** r 이 다항식 h(P) 꼴이면 h 의 계수(v 와 무관한 RF) 배열 */
function asPolyOf(r, P, v) {
  if (!r.isPoly()) return null;
  const Pa = P.num.coeffsIn(v);
  if (Pa.some((c) => dep(new RF(c), v))) return null;
  let cur = r;
  const coefs = [];
  for (let guard = 0; guard < 12; guard++) {
    if (!dep(cur, v)) {
      coefs.push(cur);
      return coefs;
    }
    // cur = q·P + rem, rem 은 v 와 무관해야 함
    const A = toCoeffArray(cur.num, v);
    const B = toCoeffArray(P.num, v);
    if (A.some((x) => x === null) || B.some((x) => x === null)) return null;
    const [q, rem] = divArr(A, B);
    const remRF = new RF(fromCoeffArray(rem, v)).div(new RF(cur.den)).mul(new RF(P.den));
    if (dep(remRF, v)) return null;
    coefs.push(remRF.div(new RF(P.den)).mul(new RF(P.den)));
    cur = new RF(fromCoeffArray(q, v)).div(new RF(cur.den)).mul(new RF(P.den));
  }
  return null;
}

/** 분자·분모에 공통으로 있는 단항식(원자 포함)을 약분 */
function cancelMono(rf) {
  const minE = (P) => {
    let mm = null;
    for (const { m } of P.terms.values()) {
      const cur = new Map(m);
      if (!mm) mm = cur;
      else for (const [w, e] of [...mm]) mm.set(w, Math.min(e, cur.get(w) || 0));
    }
    return mm || new Map();
  };
  const a = minE(rf.num);
  const b = minE(rf.den);
  const common = [];
  for (const [w, e] of a) {
    const k = Math.min(e, b.get(w) || 0);
    if (k > 0) common.push([w, k]);
  }
  if (!common.length) return rf;
  const strip = (P) =>
    Poly.fromTerms(
      [...P.terms.values()].map(({ m, c }) => ({
        m: m.map(([w, e]) => [w, e - (common.find(([z]) => z === w)?.[1] || 0)]).filter(([, e]) => e > 0),
        c,
      })),
    );
  return RF.of(strip(rf.num), strip(rf.den));
}

/** 치환적분(도함수가 곱해진 꼴): f = g(A)·A′ */
function derivativeDivides(f, v, steps, depth) {
  const cands = new Set();
  const collect = (rf) => {
    for (const P of [rf.num, rf.den])
      for (const w of P.vars(true))
        if (isAtom(w) && dep(atoms.get(w).arg, v)) {
          cands.add(w);
          collect(atoms.get(w).arg);
        }
  };
  const denFirst = new Set();
  for (const w of f.den.vars(true)) if (isAtom(w)) denFirst.add(w);
  collect(new RF(f.den));
  collect(f);
  const tries = [...cands].map((w) => ({ A: RF.var(w), name: w }));
  // 분모 자체(u′/u 꼴)와 원자의 인수들
  if (!f.den.isConst() && dep(new RF(f.den), v)) tries.push({ A: new RF(f.den), name: null });
  for (const w of cands) {
    const at = atoms.get(w);
    if (at.arg.isPoly() && !linRate(at.arg, v)) tries.push({ A: at.arg, name: null, rootOf: at.fn === "root" ? at.n : 0, atom: w });
  }
  for (const t of tries) {
    const dA = derivRF(t.A, v);
    if (dA.isZero()) continue;
    const r = cancelMono(f.div(dA));
    let g = null; // T 에 대한 식
    if (t.name) {
      const rT = r.subst(t.name, X(T));
      if (!dep(rT, v)) g = rT;
    } else {
      if (!dep(r, v)) g = r;
      else {
        const h = asPolyOf(r, t.A, v);
        if (h) g = h.reduce((acc, cf, i) => acc.add(cf.mul(X(T).pow(i))), C(0));
      }
    }
    if (!g) continue;
    let Gt;
    try {
      Gt = integrate(g, T, [], depth + 1);
    } catch (e) {
      if (globalThis.DEBUG_INT) console.log("dd fail", rfText(g), e.message);
      continue;
    }
    const u = t.A;
    steps.push(`치환: u = ${rfHtml(u)} 로 놓으면 du = ${rfHtml(dA)} dx 이고, ∫ ${rfHtml(g).replaceAll("ţ", "u")} du 가 돼요.`);
    return substRF(Gt, T, u);
  }
  return null;
}

/** 부정적분 (적분상수 제외). steps 에 과정을 적습니다. */
export function integrate(f, v, steps = [], depth = 0) {
  if (depth > 12) fail();
  if (f.isZero()) return C(0);
  if (!dep(f, v)) return f.mul(X(v));
  const hasDepAtom = (P) => [...P.vars(true)].some((w) => isAtom(w) && dep(atoms.get(w).arg, v));
  const denDep = dep(new RF(f.den), v);
  // 1) 분수식
  if (denDep && !hasDepAtom(f.num) && !hasDepAtom(f.den)) {
    const r = integrateRational(f, v, steps);
    if (r) return r;
    const s = derivativeDivides(f, v, steps, depth);
    if (s) return s;
    fail("계수에 다른 문자가 섞인 분수식은 아직 적분하지 못해요.");
  }
  // 2) 분모가 단항식이면 항별로
  if (f.den.terms.size === 1) {
    const [dt] = f.den.sortedTerms();
    const inv = dt.m.map(([w, e]) => [w, -e]);
    let out = C(0);
    let ok = true;
    for (const { m, c } of f.num.terms.values()) {
      const mm = new Map(m);
      for (const [w, e] of inv) mm.set(w, (mm.get(w) || 0) + e);
      const mono = [...mm.entries()].filter(([, e]) => e !== 0).sort((a, b) => (a[0] < b[0] ? -1 : 1));
      let r = null;
      try {
        r = integrateTerm(mono, c.div(dt.c), v, depth);
      } catch (e) {
        r = null;
      }
      if (!r) {
        ok = false;
        break;
      }
      out = out.add(r);
    }
    if (ok) return out;
  }
  // 3) 치환적분
  const s = derivativeDivides(f, v, steps, depth);
  if (s) return s;
  fail();
}

/** 부정적분 + 검산. { F, how, steps } */
function rationalizeDen(F) {
  if (F.den.terms.size !== 1) return F;
  const [t] = F.den.sortedTerms();
  let mul = C(1);
  for (const [w, e] of t.m) {
    const at = atoms.get(w);
    if (at && at.fn === "root") mul = mul.mul(RF.var(w).pow(at.n - (e % at.n)));
  }
  if (mul.isConst()) return F;
  const num = new RF(F.num).mul(mul);
  const den = new RF(F.den).mul(mul);
  return den.isPoly() || !den.isConst() ? num.div(den) : F;
}

export function antiderivative(f, v) {
  const steps = [];
  let F = integrate(f, v, steps);
  try {
    const G = rationalizeDen(F);
    if (checkEqual(G, F).ok) F = G;
  } catch (e) {
    /* 그대로 */
  }
  const back = derivRF(F, v);
  const c = checkEqual(back, f);
  if (!c.ok) throw new MathError("찾은 원시함수를 미분해 보니 원래 식과 달라서 답을 내지 않았어요.", "다른 꼴로 바꿔 써 보세요.");
  return { F, how: c.how, steps };
}

// ---------- 정적분 ----------
export function definite(f, v, a, b, scope) {
  // 구간 안에서 분모가 0 이 되는지(이상적분) 수치로 확인
  const A = a.evalNum({});
  const B = b.evalNum({});
  if (!isFinite(A) || !isFinite(B)) throw new MathError("적분 구간은 실수로 써 주세요.");
  for (let i = 0; i <= 400; i++) {
    const x = A + ((B - A) * i) / 400;
    const y = f.evalNum({ [v]: x });
    if (!isFinite(y)) throw new MathError("적분 구간 안에서 식이 정의되지 않는 점이 있어요(이상적분).", "구간을 바꾸거나 극한으로 계산해 보세요.");
  }
  const { F, how, steps } = antiderivative(f, v);
  const Fb = substRF(F, v, b, scope);
  const Fa = substRF(F, v, a, scope);
  return { F, how, steps, value: Fb.sub(Fa), Fa, Fb };
}

/** 수치 적분 (심프슨) — 정확한 값의 검산용 */
export function simpson(f, v, A, B, n = 2000) {
  const h = (B - A) / n;
  let s = 0;
  for (let i = 0; i <= n; i++) {
    const w = i === 0 || i === n ? 1 : i % 2 ? 4 : 2;
    s += w * f.evalNum({ [v]: A + i * h });
  }
  return (s * h) / 3;
}

// ---------- 극한 ----------
function valueAt(f, v, a, scope) {
  // f(a) 를 정확히. 정의되지 않으면 null
  try {
    const r = substRF(f, v, a, scope);
    const x = r.evalNum({});
    if (!isFinite(x)) return null;
    return r;
  } catch (e) {
    return null;
  }
}

function rationalAtInfinity(f, v, sign) {
  const N = arrOf(f.num, v);
  const D = arrOf(f.den, v);
  if (!N || !D) return null;
  const n = N.length - 1;
  const d = D.length - 1;
  if (n < d) return { value: C(0) };
  const lead = N[n].div(D[d]);
  if (n === d) return { value: C(lead) };
  const s = lead.sign() * (sign < 0 && (n - d) % 2 ? -1 : 1);
  return { inf: s };
}

/**
 * lim_{v→a} f. a: RF 또는 "+∞"/"-∞". side: 0, +1, −1.
 * 반환 { value?: RF, inf?: ±1, approx?: number, steps, how }
 */
export function limit(f, v, a, side, scope) {
  const steps = [];
  const atInf = a === "+∞" || a === "-∞";
  if (!dep(f, v)) return { value: f, steps, how: "exact" };
  if (atInf) {
    const sign = a === "+∞" ? 1 : -1;
    const r = rationalAtInfinity(f, v, sign);
    if (r) {
      steps.push("분수식이라 분자·분모의 최고차항을 비교했어요.");
      return { ...r, steps, how: "exact" };
    }
    // x = 1/t 로 바꿔 t → 0 극한으로
    try {
      const g = substRF(f, v, X(T).pow(-1).mul(C(sign)), scope);
      const hasPow = (rf) => [...rf.num.vars(true), ...rf.den.vars(true)].some((w) => isAtom(w) && (atoms.get(w).fn === "pow" || hasPow(atoms.get(w).arg)));
      const r = hasPow(g) ? null : limit(g, T, C(0), 1, scope);
      if (r && r.how === "exact" && !r.diverge && (r.value || r.inf === 1 || r.inf === -1)) {
        steps.push(`${v} = ${sign > 0 ? "" : "−"}1/t 로 놓고 t → 0<sup>+</sup> 의 극한을 구해요.`);
        steps.push(...r.steps.map((s) => s.replaceAll(T, "t")));
        return { ...r, steps, how: "exact" };
      }
    } catch (e) {
      /* 다른 방법 */
    }
    // 로피탈: 분자·분모를 각각 미분
    let N = new RF(f.num);
    let D = new RF(f.den);
    const big = (g) => {
      const y1 = Math.abs(g.evalNum({ [v]: sign * 100 }));
      const y2 = Math.abs(g.evalNum({ [v]: sign * 1e4 }));
      return !isFinite(y2) || (y2 > y1 + 1 && y2 > 5);
    };
    if (big(D) && !big(N) && Math.abs(N.evalNum({ [v]: sign * 1e4 })) < 1e6) {
      steps.push("분자는 유한하고 분모가 한없이 커져요.");
      return { value: C(0), steps, how: "exact" };
    }
    for (let i = 0; i < 6 && !D.isConst(); i++) {
      if (!(big(N) && big(D))) break;
      N = derivRF(N, v);
      D = derivRF(D, v);
      const q = N.div(D);
      steps.push(`∞/∞ 꼴이라 로피탈 정리: 분자·분모를 미분하면 ${rfHtml(q)}`);
      const rr = rationalAtInfinity(q, v, sign);
      if (rr) return { ...rr, steps, how: "exact" };
      N = new RF(q.num);
      D = new RF(q.den);
      if (big(D) && !big(N) && Math.abs(N.evalNum({ [v]: sign * 1e4 })) < 1e6) {
        steps.push("분자는 유한하고 분모가 한없이 커져서 0 으로 가요.");
        return { value: C(0), steps, how: "exact" };
      }
    }
    return numericLimit(f, v, (t) => sign / (t * t), steps);
  }
  // 유한한 점
  const direct = side === 0 ? valueAt(f, v, a, scope) : null;
  if (direct) {
    steps.push(`식이 ${v} = ${rfHtml(a)} 에서 연속이라 그대로 대입해요.`);
    return { value: direct, steps, how: "exact" };
  }
  let N = new RF(f.num);
  let D = new RF(f.den);
  const A0 = a.evalNum({});
  const sd = side || 1;
  const isInf = (g) => {
    const y1 = Math.abs(g.evalNum({ [v]: A0 + sd * 1e-6 }));
    const y2 = Math.abs(g.evalNum({ [v]: A0 + sd * 1e-9 }));
    return isFinite(y1) && (!isFinite(y2) || (y2 > y1 * 1.3 && y2 > 10));
  };
  // 0·∞ 꼴: 분자에 (x − a) 인수가 있고 나머지가 정의되지 않으면 N/(1/(x − a)) 로
  if (!valueAt(N, v, a, scope) && D.isConst()) {
    const lin = X(v).sub(a);
    let changed = false;
    for (let rep = 0; rep < 6 && !valueAt(N, v, a, scope); rep++) {
      const cs = N.num.coeffsIn(v).map((c) => new RF(c));
      // 조립제법
      const q = [];
      let carry = C(0);
      for (let k = cs.length - 1; k >= 1; k--) {
        carry = carry.mul(a).add(cs[k]);
        q.unshift(carry);
      }
      const rem = carry.mul(a).add(cs[0]);
      if (cs.length <= 1 || !rem.isZero()) break;
      let N1 = C(0);
      q.forEach((c, k) => (N1 = N1.add(c.mul(X(v).pow(k)))));
      N = N1.div(new RF(N.den));
      D = D.div(lin);
      changed = true;
    }
    if (changed) steps.push(`0·∞ 꼴이라 (${rfHtml(N)}) / (${rfHtml(D)}) 로 바꿔 써요.`);
  }
  for (let i = 0; i < 6; i++) {
    const n0 = valueAt(N, v, a, scope);
    const d0 = valueAt(D, v, a, scope);
    const nInf = !n0 && isInf(N);
    const dInf = !d0 && isInf(D);
    if (nInf && dInf) {
      N = derivRF(N, v);
      D = derivRF(D, v);
      const q = cancelMono(N.div(D));
      N = new RF(q.num);
      D = new RF(q.den);
      steps.push(`∞/∞ 꼴이라 로피탈 정리: 분자·분모를 미분하면 ${rfHtml(q)}`);
      continue;
    }
    if (n0 && dInf) {
      steps.push("분자는 유한하고 분모가 한없이 커져서 0 으로 가요.");
      return { value: C(0), steps, how: "exact" };
    }
    if (!n0 || !d0) break;
    if (!d0.isZero()) {
      const val = n0.div(d0);
      if (i === 0 && side !== 0) steps.push(`분모가 0 이 아니라 그대로 대입해요.`);
      return { value: val, steps, how: "exact" };
    }
    if (!n0.isZero()) {
      // c/0 → ±∞ : 부호는 양쪽에서 수치로
      const sgn = (s) => Math.sign(N.div(D).evalNum({ [v]: A0 + s * 1e-7 }));
      const L = sgn(-1);
      const R = sgn(1);
      steps.push(`분자는 ${rfHtml(n0)}, 분모는 0 이 되어 발산해요.`);
      if (side > 0) return { inf: R, steps, how: "exact" };
      if (side < 0) return { inf: L, steps, how: "exact" };
      if (L === R) return { inf: R, steps, how: "exact" };
      return { diverge: true, left: L, right: R, steps, how: "exact" };
    }
    N = derivRF(N, v);
    D = derivRF(D, v);
    const q = cancelMono(N.div(D));
    N = new RF(q.num);
    D = new RF(q.den);
    steps.push(`0/0 꼴이라 로피탈 정리: 분자·분모를 미분하면 ${rfHtml(q)}`);
  }
  const A = a.evalNum({});
  return numericLimit(f, v, (t) => A + (side || 1) * t, steps, side === 0 ? (t) => A - t : null);
}

function numericLimit(f, v, at, steps, at2 = null) {
  const seq = [1e-2, 1e-3, 1e-4, 1e-5].map((t) => f.evalNum({ [v]: at(t) }));
  let last = seq[seq.length - 1];
  if (Math.abs(last) < 1e-7) last = 0;
  if (!seq.every(isFinite) || Math.abs(last - seq[seq.length - 2]) > 1e-3 * Math.max(1, Math.abs(last))) {
    if (seq.every(isFinite) && Math.abs(last) > 1e8) return { inf: Math.sign(last), steps, how: "numeric" };
    throw new MathError("극한을 구하지 못했어요. 값이 한 곳으로 모이지 않는 것 같아요.");
  }
  if (at2) {
    const l2 = f.evalNum({ [v]: at2(1e-5) });
    if (Math.abs(l2 - last) > 1e-3 * Math.max(1, Math.abs(last))) return { diverge: true, approxL: l2, approxR: last, steps, how: "numeric" };
  }
  steps.push("기호 계산으로는 끝까지 못 가서, 점점 가까운 값을 넣어 수치로 추정했어요.");
  return { approx: last, steps, how: "numeric" };
}

export { toHtml };
