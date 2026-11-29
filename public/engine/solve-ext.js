// 더 넓은 범위의 풀이: 부등식(정확한 부호표), 절댓값·근호·지수·로그·삼각 방정식, 수치 풀이.
// 정확히 풀 수 있는 것은 정확한 값(√, π, ln, e)으로, 그렇지 않은 것은 '수치 해' 라고 밝혀서 보여 줍니다.
import { Q, MathError, checkTime } from "./rational.js";
import { Poly, RF, atoms, isAtom, toCoeffArray, fromCoeffArray, trimArr, divArr, gcdArr, IMAG } from "./poly.js";
import { univariateSignCells, verifySturmCertificate } from "./real.js";
import { solveUni, solvePolyIn, solveEquations, factorPoly, realRootsApprox, clearDenoms } from "./solve.js";
import { rfHtml, rfText, toHtml, fmtNum } from "./printer.js";
import { substRF } from "./integrate.js";
import { lnRF, expRF, sinCos } from "./transc.js";

const H = (rf) => rfHtml(rf);
const vH = (v) => toHtml({ type: "var", name: v });
const isConstName = (w) => w === "π" || w === "e" || w === IMAG;
const unknownsOf = (rf) => [...rf.vars()].filter((w) => !isConstName(w));
const isTimeout = (e) => e instanceof MathError && /오래 걸려서/.test(e.message);

/** 정확한 방법으로는 못 풀어서 수치 풀이로 넘어가야 할 때 */
class NeedNumeric extends Error {}

function atomDeps(w) {
  const at = atoms.get(w);
  const s = at.arg.vars();
  if (at.expo) for (const u of at.expo.vars()) s.add(u);
  return s;
}
/** P 안에서 v 에 의존하는 원자들 */
function vAtomsOf(P, v) {
  return [...P.vars(true)].filter((w) => isAtom(w) && atomDeps(w).has(v));
}
export function hasVAtoms(rf, v) {
  return vAtomsOf(rf.num, v).length > 0 || vAtomsOf(rf.den, v).length > 0;
}
const fnOf = (w) => atoms.get(w).fn;
const lnOfConst = (q) => lnRF(RF.const(q), factorPoly, () => {});

// ---------- 숫자 계산 ----------
function condsOK(conds, vals, tol = 1e-9) {
  for (const c of conds) {
    let y;
    try {
      y = c.rf.evalNum(vals);
    } catch {
      return false;
    }
    if (!isFinite(y)) return false;
    if (c.op === "≠" && Math.abs(y) < 1e-12) return false;
    if (c.op === ">" && !(y > -tol)) return false;
    if (c.op === "≥" && !(y >= -tol)) return false;
    if (c.op === "<" && !(y < tol)) return false;
    if (c.op === "≤" && !(y <= tol)) return false;
  }
  return true;
}
function numFn(rf, v, conds = []) {
  return (x) => {
    const vals = { [v]: x };
    if (!condsOK(conds, vals, 0)) return NaN;
    let y;
    try {
      y = rf.evalNum(vals);
    } catch {
      return NaN;
    }
    return isFinite(y) ? y : NaN;
  };
}
const numValue = (r) => (r.value ? r.value.evalNum({}) : r.approx);
const near = (a, b) => Math.abs(a - b) <= 1e-7 * (1 + Math.abs(a));

/** 실수 직선 위 표본점 (0 근처는 촘촘하게, 멀리는 듬성하게) */
function gridPoints(lo, hi, n = 6000) {
  const out = [];
  if (isFinite(lo) && isFinite(hi) && hi - lo < 1e4) {
    for (let i = 0; i <= n; i++) out.push(lo + ((hi - lo) * i) / n);
    return out;
  }
  const a = Math.asinh(lo);
  const b = Math.asinh(hi);
  for (let i = 0; i <= n; i++) out.push(Math.sinh(a + ((b - a) * i) / n));
  return out;
}

function bisect(f, a, b, fa) {
  for (let k = 0; k < 200; k++) {
    const m = (a + b) / 2;
    if (m === a || m === b) break;
    const fm = f(m);
    if (!isFinite(fm)) break;
    if (fm === 0) return m;
    if ((fa < 0) === (fm < 0)) {
      a = m;
      fa = fm;
    } else b = m;
  }
  return (a + b) / 2;
}

/** f(x) = 0 의 실근을 [lo, hi] 에서 수치로 찾기 (부호 변화 + 접하는 근) */
export function numericRoots(f, lo, hi) {
  const xs = gridPoints(lo, hi);
  const ys = xs.map((x) => f(x));
  const roots = [];
  const scale = Math.max(1e-300, ...ys.filter(isFinite).map(Math.abs).slice(0, 2000));
  const okRoot = (x) => {
    const y = f(x);
    if (!isFinite(y)) return false;
    // 극(분모 0)에서의 가짜 부호 변화를 걸러냄
    const h = 1e-6 * (1 + Math.abs(x));
    const around = Math.max(Math.abs(f(x - h)), Math.abs(f(x + h)));
    return Math.abs(y) < 1e-8 * (1 + Math.min(scale, 1e6)) && around < 1e3 * (1 + Math.abs(y) + h * 1e6);
  };
  const push = (x) => {
    if (!roots.some((r) => Math.abs(r - x) < 1e-8 * (1 + Math.abs(x)))) roots.push(x);
  };
  for (let i = 0; i < xs.length; i++) {
    if (i % 512 === 0) checkTime();
    const y = ys[i];
    if (y === 0) {
      // 이웃도 0 이면 (넘침·아래넘침으로 납작해진 곳) 근으로 보지 않음
      if (!(ys[i - 1] === 0 || ys[i + 1] === 0)) push(xs[i]);
      continue;
    }
    if (i + 1 < xs.length && isFinite(y) && isFinite(ys[i + 1]) && ys[i + 1] !== 0 && (y < 0) !== (ys[i + 1] < 0)) {
      const r = bisect(f, xs[i], xs[i + 1], y);
      if (okRoot(r)) push(r);
    }
    // 접하는 근: |f| 의 극소가 0 에 가까움
    if (i > 0 && i + 1 < xs.length && isFinite(y) && isFinite(ys[i - 1]) && isFinite(ys[i + 1]) && Math.abs(y) <= Math.abs(ys[i - 1]) && Math.abs(y) <= Math.abs(ys[i + 1]) && (y < 0) === (ys[i - 1] < 0) && (y < 0) === (ys[i + 1] < 0)) {
      let a = xs[i - 1];
      let b = xs[i + 1];
      const g = (x) => Math.abs(f(x));
      for (let k = 0; k < 120; k++) {
        const m1 = a + (b - a) * 0.382;
        const m2 = a + (b - a) * 0.618;
        if (g(m1) < g(m2)) b = m2;
        else a = m1;
      }
      const m = (a + b) / 2;
      if (Math.abs(f(m)) < 1e-10 * (1 + Math.min(scale, 1e6))) push(m);
    }
  }
  return roots.sort((a, b) => a - b);
}

// ---------- 한 변수 방정식 ----------
function absCases(N, v, absA, ctx, depth) {
  if (absA.length > 4) throw new NeedNumeric();
  ctx.steps.push(`절댓값 안의 부호에 따라 ${1 << absA.length}가지 경우로 나눠요.`);
  const roots = [];
  const general = [];
  for (let mask = 0; mask < 1 << absA.length; mask++) {
    let R = new RF(N);
    const conds = [];
    const desc = [];
    absA.forEach((a, i) => {
      const u = atoms.get(a).arg;
      const pos = !((mask >> i) & 1);
      R = R.subst(a, pos ? u : u.neg());
      conds.push(pos ? { rf: u, op: "≥" } : { rf: u, op: "<" });
      desc.push(`${H(u)} ${pos ? "≥" : "&lt;"} 0`);
    });
    const sub = { ...ctx, steps: [] };
    let r;
    try {
      r = solveSingle(R.num, v, sub, depth + 1);
    } catch (e) {
      if (e instanceof NeedNumeric) throw e;
      throw e;
    }
    const kept = r.roots.filter((x) => condsOK(conds, { [v]: numValue(x) }, 1e-12));
    ctx.steps.push(`경우 ${desc.join(", ")}: ${H(R)} = 0 → ${kept.length ? kept.map((x) => `${vH(v)} = ${ptHtml(x)}`).join(", ") : "이 경우에는 해가 없어요"}`);
    roots.push(...kept);
    general.push(...r.general);
    if (sub.identity) ctx.steps.push("　이 경우에는 범위 안의 모든 수가 해예요.");
    if (sub.identity) ctx.rangeIdentity = (ctx.rangeIdentity || []).concat([conds]);
  }
  return { roots, general };
}

function rootElim(N, v, r, ctx, depth) {
  const at = atoms.get(r);
  const n = at.n;
  const P = at.arg;
  const cs = N.coeffsIn(r).map((c) => new RF(c));
  let M;
  if (cs.length === 2) {
    const [A, B] = cs;
    M = A.pow(n).sub(B.neg().pow(n).mul(P));
    ctx.steps.push(`${H(RF.var(r))} 만 한쪽에 남기면 ${H(B)}·${H(RF.var(r))} = ${H(A.neg())}, 양변을 ${n === 2 ? "제곱" : n + "제곱"}하면: ${H(M)} = 0`);
  } else if (cs.length === 3 && n === 3) {
    const [A, B, C] = cs;
    M = A.pow(3).add(B.pow(3).mul(P)).add(C.pow(3).mul(P.pow(2))).sub(RF.const(3).mul(A).mul(B).mul(C).mul(P));
    ctx.steps.push(`∛ 를 없애도록 정리하면: ${H(M)} = 0`);
  } else throw new NeedNumeric();
  ctx.squared = true;
  return solveSingle(clearDenoms(M.num), v, ctx, depth + 1);
}

/** 삼각방정식: 같은 각 u = q·v 의 sin, cos 만 있을 때 일반해 */
function trigSolve(N, v, A, ctx) {
  const labels = new Set(A.map((a) => atoms.get(a).label));
  if (labels.size !== 1) return null;
  const at0 = atoms.get(A[0]);
  const u = at0.arg;
  if (!u.isPoly()) return null;
  const ucs = u.num.coeffsIn(v);
  if (ucs.length !== 2 || !ucs[0].isZero() || !ucs[1].isConst()) return null;
  if ([...u.num.vars(true)].some((w) => w !== v)) return null;
  const qv = ucs[1].constValue().div(u.den.constValue());
  const s = at0.fn === "sin" ? A[0] : at0.partner;
  const c = at0.fn === "cos" ? A[0] : at0.partner;
  if ([...N.vars(true)].includes(v)) return null;
  const [A0, B0] = N.coeffsIn(s);
  const Ap = A0 || new Poly();
  const Bp = B0 || new Poly();
  if ([Ap, Bp].some((p) => [...p.vars(true)].some((w) => w !== c && !(isAtom(w) && !atomDeps(w).has(v)) && !isConstName(w)))) return null;
  let Pc;
  const sH = H(RF.var(s));
  const cH = H(RF.var(c));
  if (Bp.isZero()) {
    Pc = Ap;
    ctx.steps.push(`${cH} 에 대한 방정식이에요: ${H(new RF(Pc))} = 0`);
  } else {
    Pc = Ap.mul(Ap).sub(Bp.mul(Bp).mul(Poly.const(1).sub(Poly.var(c).pow(2))));
    if (Ap.isZero()) Pc = Bp.mul(Bp).mul(Poly.const(1).sub(Poly.var(c).pow(2)));
    ctx.steps.push(`${sH} = ${H(RF.of(Ap.neg(), Bp))} 를 sin² + cos² = 1 에 넣으면 ${cH} 에 대한 식: ${H(new RF(Pc))} = 0`);
  }
  if (Pc.isZero()) return null;
  const sub = [];
  const cr = solvePolyIn(clearDenoms(Pc), c, sub);
  ctx.steps.push(...sub.map((x) => "　" + x));
  const pairs = [];
  for (const root of cr.roots) {
    const cn = numValue(root);
    if (!(Math.abs(cn) <= 1 + 1e-12)) continue;
    const exact = !!root.value && !root.numericOnly;
    const cand = [];
    let Bv = null;
    if (!Bp.isZero()) Bv = exact ? new RF(Bp).subst(c, root.value) : null;
    const evC = (P) => P.subst(c, Poly.var("\u0002c")).evalNum({ "\u0002c": cn });
    const bNum = Bp.isZero() ? 0 : evC(Bp);
    const bZero = Bp.isZero() || (Bv ? Bv.isZero() : Math.abs(bNum) < 1e-12);
    if (bZero) {
      const sn = Math.sqrt(Math.max(0, 1 - cn * cn));
      cand.push({ sn, sv: null }, { sn: -sn, sv: null });
    } else {
      const sv = exact ? new RF(Ap).subst(c, root.value).neg().div(Bv) : null;
      cand.push({ sn: -evC(Ap) / bNum, sv });
    }
    for (const k of cand) {
      if (Math.abs(k.sn * k.sn + cn * cn - 1) > 1e-7) continue;
      pairs.push({ cn, sn: k.sn, cv: exact ? root.value : null, sv: k.sv });
    }
  }
  // 각 θ ∈ [0, 2π)
  const thetas = [];
  for (const p of pairs) {
    let th = Math.atan2(p.sn, p.cn);
    if (th < -1e-12) th += 2 * Math.PI;
    if (th < 0) th = 0;
    if (thetas.some((t) => Math.abs(t.num - th) < 1e-9)) continue;
    let exactQ = null;
    for (const d of [1, 2, 3, 4, 6]) {
      const k = Math.round((th / Math.PI) * d);
      if (Math.abs(th - (k * Math.PI) / d) < 1e-9) {
        const q = new Q(BigInt(k), BigInt(d));
        const sc = sinCos(RF.const(q).mul(RF.var("π")));
        const sOk = p.sv ? sc[0].equals(p.sv) : Math.abs(sc[0].evalNum({}) - p.sn) < 1e-12;
        const cOk = p.cv ? sc[1].equals(p.cv) : Math.abs(sc[1].evalNum({}) - p.cn) < 1e-12;
        if (sOk && cOk) exactQ = q;
        break;
      }
    }
    thetas.push({ num: th, q: exactQ, exact: exactQ !== null && (!!p.cv || !!p.sv || true) });
  }
  thetas.sort((a, b) => a.num - b.num);
  if (!thetas.length) {
    ctx.steps.push(`−1 ≤ ${cH} ≤ 1 인 근이 없어서 해가 없어요.`);
    return { roots: [], general: [] };
  }
  // 주기 찾기: θ 들이 2π/m 만큼 돌려도 그대로면 주기는 2π/m
  let m = 1;
  for (let k = thetas.length; k >= 2; k--) {
    const P = (2 * Math.PI) / k;
    const ok = thetas.every((t) => thetas.some((w) => {
      let d = (t.num + P - w.num) % (2 * Math.PI);
      if (d < 0) d += 2 * Math.PI;
      return d < 1e-8 || 2 * Math.PI - d < 1e-8;
    }));
    if (ok) {
      m = k;
      break;
    }
  }
  const per = (2 * Math.PI) / m;
  const reps = thetas.filter((t) => t.num < per - 1e-9);
  const qAbs = qv.abs();
  const periodRF = RF.const(new Q(2n, BigInt(m)).div(qAbs)).mul(RF.var("π"));
  const general = reps.map((t) => {
    const base = t.q !== null ? RF.const(t.q.div(qv)).mul(RF.var("π")) : null;
    const baseNum = t.num / qv.toNumber();
    return { base, baseNum, period: periodRF, periodNum: per / qAbs.toNumber(), v };
  });
  ctx.steps.push(`한 바퀴(0 ≤ 각 &lt; 2π) 안의 각: ${thetas.map((t) => (t.q !== null ? H(RF.const(t.q).mul(RF.var("π"))) : "≈ " + fmtNum(t.num))).join(", ")}${m > 1 ? ` → ${H(RF.const(new Q(2n, BigInt(m))).mul(RF.var("π")))} 마다 되풀이돼요` : ""}`);
  return { roots: [], general };
}

/** 지수 a·(지수 원자들) = b·(지수 원자들) 꼴: 양변에 ln */
function expTwoTerm(N, v, ctx) {
  const terms = [...N.terms.values()];
  if (terms.length !== 2) return null;
  for (const t of terms) for (const [w] of t.m) if (!(w === "e" || (isAtom(w) && fnOf(w) === "exp"))) return null;
  const [t1, t2] = terms;
  const K = t2.c.neg().div(t1.c);
  if (K.sign() <= 0) {
    ctx.steps.push("지수식은 항상 양수라서 두 항이 서로 지울 수 없어요. 해가 없어요.");
    return { roots: [], general: [] };
  }
  const lnM = (m) => {
    let out = RF.const(0);
    for (const [w, e] of m) {
      if (w === "e") {
        out = out.add(RF.const(e));
        continue;
      }
      const at = atoms.get(w);
      const lnb = at.base === "e" ? RF.const(1) : lnOfConst(new Q(BigInt(at.base)));
      out = out.add(at.arg.mul(lnb).mul(RF.const(e)));
    }
    return out;
  };
  const eq = lnM(t1.m).sub(lnM(t2.m)).sub(lnOfConst(K));
  ctx.steps.push(`양변에 ln 을 취하면: ${H(eq)} = 0`);
  const r = solvePolyIn(clearDenoms(eq.num), v, ctx.steps);
  return { roots: r.roots, general: [] };
}

/** t = (원자) 로 치환해서 t 의 다항식으로 푼 뒤, 원자 = t₀ 를 다시 푼다 */
function singleAtomSolve(N, v, a, ctx, depth) {
  if ([...N.vars(true)].includes(v)) throw new NeedNumeric();
  const at = atoms.get(a);
  const tH = H(RF.var(a));
  const sub = [];
  ctx.steps.push(`t = ${tH} 로 놓으면 t 에 대한 방정식이에요.`);
  const r = solvePolyIn(N, a, sub);
  ctx.steps.push(...sub.map((x) => "　" + x));
  const roots = [];
  for (const root of r.roots) {
    const t0n = numValue(root);
    const exact = !!root.value && !root.numericOnly && root.value.isConst();
    const symbolic = !!root.value && !root.numericOnly && !exact && unknownsOf(root.value).length === 0 && root.value.isPoly();
    if (at.fn === "exp" && symbolic && t0n > 0) {
      let L = null;
      try {
        L = lnRF(root.value, factorPoly, () => {});
      } catch (e) {
        if (isTimeout(e)) throw e;
      }
      if (L && [...L.num.vars(true)].every((w) => isAtom(w) && fnOf(w) === "ln" && atoms.get(w).arg.isConst())) {
        const lnb = at.base === "e" ? RF.const(1) : lnOfConst(new Q(BigInt(at.base)));
        const eq = at.arg.mul(lnb).sub(L);
        ctx.steps.push(`${tH} = ${H(root.value)} 에서 ${H(at.arg)} = ${H(L.div(lnb))}`);
        roots.push(...solveSingle(clearDenoms(eq.num), v, ctx, depth + 1).roots);
        continue;
      }
      if (L && L.isConst()) {
        const lnb = at.base === "e" ? RF.const(1) : lnOfConst(new Q(BigInt(at.base)));
        const eq = at.arg.mul(lnb).sub(L);
        ctx.steps.push(`${tH} = ${H(root.value)} 에서 ${H(at.arg)} = ${H(L.div(lnb))}`);
        roots.push(...solveSingle(clearDenoms(eq.num), v, ctx, depth + 1).roots);
        continue;
      }
    }
    if (at.fn === "exp") {
      if (!(t0n > 0)) {
        ctx.steps.push(`${tH} = ${ptHtml(root)} 는 음수(또는 0)라서 안 돼요 (지수는 항상 양수).`);
        continue;
      }
      const lnb = at.base === "e" ? RF.const(1) : lnOfConst(new Q(BigInt(at.base)));
      if (exact) {
        const eq = at.arg.mul(lnb).sub(lnOfConst(root.value.constValue()));
        ctx.steps.push(`${tH} = ${H(root.value)} 에서 ${H(at.arg)} = ${H(lnOfConst(root.value.constValue()).div(lnb))}`);
        roots.push(...solveSingle(clearDenoms(eq.num), v, ctx, depth + 1).roots);
      } else {
        const target = Math.log(t0n) / (at.base === "e" ? 1 : Math.log(Number(at.base)));
        roots.push(...numericPolyEq(at.arg, v, target));
      }
    } else if (at.fn === "ln" || at.fn === "lnabs") {
      const P = at.fn === "ln" ? at.arg : at.arg.mul(at.arg);
      const k = at.fn === "ln" ? 1 : 2;
      if (exact) {
        const rhs = expRF("e", RF.const(root.value.constValue().mul(new Q(BigInt(k)))));
        const eq = P.sub(rhs);
        ctx.steps.push(`${tH} = ${H(root.value)} 에서 ${H(P)} = ${H(rhs)}`);
        roots.push(...solveSingle(clearDenoms(eq.num), v, ctx, depth + 1).roots);
      } else roots.push(...numericPolyEq(P, v, Math.exp(k * t0n)));
    } else if (at.fn === "root" && at.n % 2 === 0 && t0n < 0) {
      continue;
    } else throw new NeedNumeric();
  }
  return { roots, general: [] };
}

/** 다항식(분수식) P(v) = target (실수) 의 근을 수치로 */
function numericPolyEq(P, v, target) {
  const num = P.num.sub(P.den.scale(qFromFloat(target)));
  if ([...num.vars(true)].some((w) => w !== v)) throw new NeedNumeric();
  const arr = toCoeffArray(num, v).map((c) => c.toNumber());
  return realRootsApprox(arr).map((x) => ({ approx: x, mult: 1 }));
}
function qFromFloat(x) {
  if (!isFinite(x)) throw new NeedNumeric();
  const s = 1e15 / Math.max(1, 10 ** Math.ceil(Math.log10(Math.abs(x) + 1)));
  return new Q(BigInt(Math.round(x * s)), BigInt(Math.round(s)));
}

/** Σ cᵢ·ln(Pᵢ) + (상수) = 0  →  Π Pᵢ^cᵢ = e^(−상수) */
function lnCombine(N, v, ctx, depth) {
  const lin = [];
  let R = new Poly();
  for (const t of N.terms.values()) {
    const va = t.m.filter(([w]) => isAtom(w) && atomDeps(w).has(v));
    if (!va.length) {
      if (t.m.some(([w]) => w === v)) return null;
      R = R.add(Poly.fromTerms([{ m: t.m, c: t.c }]));
      continue;
    }
    if (t.m.length !== 1 || t.m[0][1] !== 1) return null;
    const w = t.m[0][0];
    if (fnOf(w) !== "ln" && fnOf(w) !== "lnabs") return null;
    lin.push({ w, c: t.c });
  }
  // 상수 부분: r0 + Σ qⱼ ln(pⱼ)
  let r0 = Q.ZERO;
  const lnConst = [];
  for (const t of R.terms.values()) {
    if (!t.m.length) {
      r0 = r0.add(t.c);
      continue;
    }
    if (t.m.length === 1 && t.m[0][1] === 1 && fnOf(t.m[0][0]) === "ln" && atoms.get(t.m[0][0]).arg.isConst()) {
      lnConst.push({ p: atoms.get(t.m[0][0]).arg.constValue(), c: t.c });
      continue;
    }
    return null;
  }
  let L = 1n;
  for (const x of [...lin, ...lnConst]) L = (L * x.c.d) / gcdB(L, x.c.d);
  const k = new Q(L);
  let left = RF.const(1);
  let right = expRF("e", RF.const(r0.mul(k).neg()));
  const mulPow = (side, base, e) => (e > 0 ? [side[0].mul(base.pow(e)), side[1]] : [side[0], side[1].mul(base.pow(-e))]);
  let sides = [left, right];
  for (const x of lin) {
    const at = atoms.get(x.w);
    const e = Number(x.c.mul(k).n);
    const base = fnOf(x.w) === "ln" ? at.arg : at.arg.mul(at.arg);
    const ee = fnOf(x.w) === "ln" ? e : e; // ln|u| = ½ ln u²: 지수를 반으로
    if (fnOf(x.w) === "lnabs") {
      if (e % 2) {
        sides = mulPow(sides, at.arg.mul(at.arg), e);
        sides[1] = sides[1].mul(RF.const(1)); // e 가 홀수면 양변 제곱
        sides = [sides[0].pow(1), sides[1]];
        // (u²)^e = R² 로 맞추기 위해 R 도 제곱
        sides = [sides[0], sides[1]];
        return null;
      }
      sides = mulPow(sides, base, e / 2);
    } else sides = mulPow(sides, base, ee);
  }
  for (const x of lnConst) sides = mulPow(sides, RF.const(x.p), Number(x.c.mul(k).n));
  const eq = sides[0].sub(sides[1]);
  ctx.steps.push(`로그를 하나로 모은 뒤 지수로 바꾸면: ${H(sides[0])} = ${H(sides[1])}`);
  ctx.steps.push("(로그 안은 양수여야 하므로 마지막에 확인해요.)");
  return solveSingle(clearDenoms(eq.num), v, ctx, depth + 1);
}
function gcdB(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}

function solveSingle(N, v, ctx, depth = 0) {
  checkTime();
  if (depth > 8) throw new NeedNumeric();
  if (N.isZero()) {
    ctx.identity = true;
    return { roots: [], general: [] };
  }
  const A = vAtomsOf(N, v);
  if (!A.length) {
    const r = solvePolyIn(N, v, ctx.steps);
    if (r.identity) ctx.identity = true;
    ctx.complex.push(...r.complex);
    return { roots: r.roots, general: [] };
  }
  // 항마다 공통으로 곱해진 지수 원자(항상 양수)는 나눠서 없앰
  const expA = A.filter((a) => fnOf(a) === "exp" || (fnOf(a) === "pow" && false));
  for (const a of expA) {
    let minE = Infinity;
    for (const t of N.terms.values()) minE = Math.min(minE, t.m.find(([w]) => w === a)?.[1] ?? 0);
    if (minE > 0 && minE < Infinity) {
      let M = new Poly();
      for (const t of N.terms.values()) M = M.add(Poly.fromTerms([{ m: t.m.map(([w, e]) => [w, w === a ? e - minE : e]).filter(([, e]) => e !== 0), c: t.c }]));
      ctx.steps.push(`${H(RF.var(a))} 는 항상 양수라서 양변을 나눠도 돼요: ${H(new RF(M))} = 0`);
      return solveSingle(M, v, ctx, depth + 1);
    }
  }
  const absA = A.filter((a) => fnOf(a) === "abs");
  if (absA.length) return absCases(N, v, absA, ctx, depth);
  const rootA = A.filter((a) => fnOf(a) === "root");
  if (rootA.length) {
    // 바깥쪽(다른 근호 안에 들어 있지 않은) 근호부터
    const r = rootA.find((a) => !rootA.some((b) => b !== a && [...atoms.get(b).arg.vars(true)].includes(a))) || rootA[0];
    return rootElim(N, v, r, ctx, depth);
  }
  if (A.every((a) => fnOf(a) === "sin" || fnOf(a) === "cos")) {
    const r = trigSolve(N, v, A, ctx);
    if (r) return r;
    throw new NeedNumeric();
  }
  if (A.every((a) => fnOf(a) === "exp")) {
    const r = expTwoTerm(N, v, ctx);
    if (r) return r;
    if (A.length === 1) return singleAtomSolve(N, v, A[0], ctx, depth);
    throw new NeedNumeric();
  }
  if (A.every((a) => fnOf(a) === "ln" || fnOf(a) === "lnabs")) {
    const r = lnCombine(N, v, ctx, depth);
    if (r) return r;
    if (A.length === 1) return singleAtomSolve(N, v, A[0], ctx, depth);
  }
  throw new NeedNumeric();
}

export function ptHtml(r) {
  if (r.value && !r.numericOnly) {
    const h = H(r.value);
    if (r.value.isConst()) return h;
    const c = r.value.evalNum({});
    return isFinite(c) && !/^-?\d+$/.test(h) ? `${h} <span class="approx">≈ ${fmtNum(c)}</span>` : h;
  }
  return `≈ ${fmtNum(numValue(r))}`;
}

/** 범위 문자열 */
function parseRange(range, fallback) {
  return range ? [range.lo, range.hi] : fallback;
}

/**
 * 한 변수 방정식 d = 0 (d: RF).
 * 반환 { steps, roots: [{value?, approx, mult, check: "exact"|"numeric"}], general: [...], identity, complex, numeric, range }
 */
export function solveOneVar(d, v, conds = [], range = null) {
  const ctx = { steps: [], complex: [], identity: false };
  const f = numFn(d, v, conds);
  let exact = null;
  let reason = null;
  const N = clearDenoms(d.num);
  if (!d.den.isConst() && unknownsOf(new RF(d.den)).length) ctx.steps.push(`분모를 없애고 정리하면 ${H(new RF(N))} = 0 (단, 분모 ${H(new RF(d.den))} ≠ 0)`);
  else if (hasVAtoms(d, v)) ctx.steps.push(`모든 항을 왼쪽으로 옮기면: ${H(new RF(N))} = 0`);
  try {
    exact = solveSingle(N, v, ctx, 0);
  } catch (e) {
    if (isTimeout(e)) throw e;
    if (!(e instanceof NeedNumeric) && !(e instanceof MathError)) throw e;
    reason = e instanceof MathError ? e.message : null;
  }
  const out = { steps: ctx.steps, roots: [], general: [], identity: ctx.identity, complex: ctx.complex, numeric: false };
  if (ctx.identity && !ctx.rangeIdentity) return out;
  if (ctx.rangeIdentity) {
    out.identity = false;
    out.rangeIdentity = ctx.rangeIdentity;
  }
  const accept = (x) => {
    const xv = numValue(x);
    if (!isFinite(xv)) return null;
    if (!condsOK(conds, { [v]: xv })) return null;
    const y = f(xv);
    if (!isFinite(y)) return null;
    let check = null;
    if (x.value && !x.numericOnly) {
      try {
        const dv = substRF(d, v, x.value);
        if (dv.isZero()) check = "exact";
      } catch (e) {
        if (isTimeout(e)) throw e;
      }
    }
    if (!check) {
      const h = 1e-6 * (1 + Math.abs(xv));
      const sc = 1 + Math.abs(f(xv + h)) + Math.abs(f(xv - h));
      if (Math.abs(y) < 1e-7 * sc || Math.abs(y) < 1e-9) check = "numeric";
    }
    return check ? { ...x, check } : null;
  };
  if (exact) {
    let dropped = 0;
    for (const x of exact.roots) {
      const a = accept(x);
      if (!a) {
        dropped++;
        continue;
      }
      const dup = out.roots.find((r) => near(numValue(r), numValue(a)));
      if (dup) {
        if (dup.check !== "exact" && a.check === "exact") Object.assign(dup, a);
        continue;
      }
      out.roots.push(a);
    }
    if (dropped) out.steps.push(ctx.squared ? "제곱하면서 생긴 가짜 근(원래 식에 넣으면 성립하지 않는 값)과 정의역 밖의 값은 뺐어요." : "정의역(분모 ≠ 0, 로그 안 > 0, √ 안 ≥ 0, 경우의 조건)을 만족하지 않는 값은 뺐어요.");
    for (const g of exact.general) {
      const ok = [0, 1, -1].every((k) => {
        const xv = g.baseNum + k * g.periodNum;
        const y = f(xv);
        return isFinite(y) && Math.abs(y) < 1e-7;
      });
      if (!ok) continue;
      let check = "numeric";
      if (g.base) {
        try {
          if (substRF(d, v, g.base).isZero()) check = "exact";
        } catch (e) {
          if (isTimeout(e)) throw e;
        }
      }
      out.general.push({ ...g, check });
    }
  }
  // 수치 풀이: 정확한 방법이 없었거나, 초월식이라 놓친 근이 있을 수 있을 때
  const transcendental = hasVAtoms(d, v);
  if (!exact) {
    if (unknownsOf(d).some((w) => w !== v)) {
      if (!exact) throw new MathError(reason || `${v} 말고 다른 문자가 섞여 있어서 풀지 못해요.`);
    } else {
      const trig = A_has(d, v, ["sin", "cos"]) && !d.num.vars(true).has(v) && !d.den.vars(true).has(v);
      const [lo, hi] = parseRange(range, trig ? [-10, 10] : [-1e6, 1e6]);
      const nr = numericRoots(f, lo, hi);
      let added = 0;
      for (const x of nr) {
        if (out.roots.some((r) => near(numValue(r), x))) continue;
        // 뉴턴법으로 다듬기
        let y = x;
        for (let k = 0; k < 8; k++) {
          const h = 1e-7 * (1 + Math.abs(y));
          const fy = f(y);
          const dfy = (f(y + h) - f(y - h)) / (2 * h);
          if (!isFinite(fy) || !isFinite(dfy) || dfy === 0) break;
          const y2 = y - fy / dfy;
          if (!isFinite(f(y2)) || Math.abs(f(y2)) > Math.abs(fy)) break;
          y = y2;
        }
        const sv = snapValue(y, 1e-7);
        let exactHit = false;
        if (sv) {
          try {
            exactHit = substRF(d, v, sv).isZero();
          } catch (e) {
            if (isTimeout(e)) throw e;
          }
        }
        out.roots.push(exactHit ? { value: sv, mult: 1, check: "exact" } : { approx: y, mult: 1, check: "numeric", numericOnly: true });
        added++;
      }
      out.roots.sort((a, b) => numValue(a) - numValue(b));
      if (!exact || added) {
        out.numeric = true;
        out.range = [lo, hi];
        out.steps.push(
          !exact
            ? `정확한 풀이 공식이 없는 식이라 ${rangeText(v, lo, hi)} 에서 수치로 근을 찾았어요 (부호 변화 + 이분법 + 뉴턴법).`
            : `수치로 ${rangeText(v, lo, hi)} 를 더 살펴서 근 ${added}개를 더 찾았어요.`,
        );
        if (trig && !range) out.steps.push("삼각함수가 있어서 근이 끝없이 많을 수 있어요. 범위를 바꾸려면 끝에 , x = 0..10 처럼 써 주세요.");
      }
    }
  }
  out.roots.sort((a, b) => numValue(a) - numValue(b));
  return out;
}
function rangeText(v, lo, hi) {
  return `${fmtNum(lo)} ≤ ${vH(v)} ≤ ${fmtNum(hi)}`;
}
function A_has(d, v, fns) {
  return [...vAtomsOf(d.num, v), ...vAtomsOf(d.den, v)].some((a) => fns.includes(fnOf(a)));
}

/** 일반해 html: x = π/6 + 2nπ */
export function generalHtml(g) {
  const per = g.period.mul(RF.var("n"));
  const baseH = g.base ? (g.base.isZero() ? "" : H(g.base)) : `≈ ${fmtNum(g.baseNum)}`;
  if (!baseH) return `${vH(g.v)} = ${H(per)}`;
  return g.base ? `${vH(g.v)} = ${baseH} + ${H(per)}` : `${vH(g.v)} ${baseH} + ${H(per)}`;
}
export function generalText(g) {
  const per = rfText(g.period.mul(RF.var("n")));
  if (!g.base) return `${g.v}≈${fmtNum(g.baseNum)}+${per}`;
  return g.base.isZero() ? `${g.v}=${per}` : `${g.v}=${rfText(g.base)}+${per}`;
}
/** 일반해에서 [0, 2π) 안의 값들 */
export function generalInRange(gens, lo = 0, hi = 2 * Math.PI) {
  const out = [];
  for (const g of gens) {
    const kmin = Math.ceil((lo - g.baseNum) / g.periodNum - 1e-9);
    for (let k = kmin; g.baseNum + k * g.periodNum < hi - 1e-9 && out.length < 40; k++) {
      const num = g.baseNum + k * g.periodNum;
      out.push({ num, value: g.base ? g.base.add(g.period.mul(RF.const(k))) : null });
    }
  }
  return out.sort((a, b) => a.num - b.num);
}

// ---------- 연립방정식 (초월식 포함, 수치 풀이) ----------
function lcg(seed) {
  let s = seed >>> 0;
  return () => {
    s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
    return s / 4294967296;
  };
}
function gaussSolve(A, b) {
  const n = b.length;
  const M = A.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) {
    let p = c;
    for (let r = c + 1; r < n; r++) if (Math.abs(M[r][c]) > Math.abs(M[p][c])) p = r;
    if (Math.abs(M[p][c]) < 1e-14) return null;
    [M[c], M[p]] = [M[p], M[c]];
    for (let r = 0; r < n; r++) {
      if (r === c) continue;
      const k = M[r][c] / M[c][c];
      for (let j = c; j <= n; j++) M[r][j] -= k * M[c][j];
    }
  }
  return M.map((r, i) => r[n] / r[i]);
}

/** 수치 연립방정식: 여러 시작점에서 뉴턴법 */
export function numericSystem(ds, vars, conds = []) {
  const n = vars.length;
  const F = (x) => {
    const vals = {};
    vars.forEach((v, i) => (vals[v] = x[i]));
    if (!condsOK(conds, vals, 0)) return null;
    const out = ds.map((d) => {
      try {
        return d.evalNum(vals);
      } catch {
        return NaN;
      }
    });
    return out.every(isFinite) ? out : null;
  };
  const norm = (y) => Math.sqrt(y.reduce((s, a) => s + a * a, 0));
  const sols = [];
  const rnd = lcg(12345);
  const starts = [];
  const grid = n <= 2 ? [-4, -1.5, -0.5, 0.3, 1, 2.5, 6] : [-3, -0.7, 0.4, 1.3, 4];
  const rec = (pre) => {
    if (pre.length === n) return starts.push(pre);
    for (const g of grid) rec([...pre, g]);
  };
  if (n <= 3) rec([]);
  for (let k = 0; k < 80; k++) starts.push(vars.map(() => (rnd() - 0.5) * (k < 40 ? 8 : 40)));
  for (let si = 0; si < starts.length; si++) {
    checkTime();
    let x = starts[si].slice();
    let y = F(x);
    if (!y) continue;
    for (let it = 0; it < 80; it++) {
      const J = ds.map(() => new Array(n).fill(0));
      let bad = false;
      for (let j = 0; j < n && !bad; j++) {
        const h = 1e-7 * (1 + Math.abs(x[j]));
        const xp = x.slice();
        const xm = x.slice();
        xp[j] += h;
        xm[j] -= h;
        const yp = F(xp);
        const ym = F(xm);
        if (!yp || !ym) bad = true;
        else for (let i = 0; i < ds.length; i++) J[i][j] = (yp[i] - ym[i]) / (2 * h);
      }
      if (bad) break;
      let step;
      if (ds.length === n) step = gaussSolve(J, y.map((a) => -a));
      else {
        // 최소제곱: (JᵀJ) s = −Jᵀy
        const JT = Array.from({ length: n }, (_, a) => ds.map((_, i) => J[i][a]));
        const A = JT.map((r) => JT.map((c) => r.reduce((s, val, i) => s + val * c[i], 0)));
        const b = JT.map((r) => -r.reduce((s, val, i) => s + val * y[i], 0));
        step = gaussSolve(A, b);
      }
      if (!step) break;
      let t = 1;
      let moved = false;
      const ny = norm(y);
      for (let ls = 0; ls < 30; ls++) {
        const x2 = x.map((a, i) => a + t * step[i]);
        const y2 = F(x2);
        if (y2 && norm(y2) < ny) {
          x = x2;
          y = y2;
          moved = true;
          break;
        }
        t /= 2;
      }
      if (!moved || norm(y) < 1e-14) break;
    }
    if (!y || norm(y) > 1e-9 * (1 + Math.max(...x.map(Math.abs)))) continue;
    if (x.some((a) => Math.abs(a) > 1e8)) continue;
    if (sols.some((s) => s.every((a, i) => Math.abs(a - x[i]) < 1e-6 * (1 + Math.abs(a))))) continue;
    sols.push(x);
  }
  sols.sort((a, b) => {
    for (let i = 0; i < n; i++) if (Math.abs(a[i] - b[i]) > 1e-9) return a[i] - b[i];
    return 0;
  });
  return sols.map((x) => new Map(vars.map((v, i) => [v, { approx: Math.abs(x[i]) < 1e-12 ? 0 : x[i], mult: 1, numericOnly: true }])));
}

/** 수치 해를 정확한 값으로 맞춰 보고, 모든 식에 넣어 0 이면 정확한 해로 바꿈 */
function snapSolutions(sols, ds, vars) {
  return sols.map((m) => {
    const vals = vars.map((v) => snapValue(numValue(m.get(v)), 1e-6));
    if (vals.some((x) => !x)) return m;
    try {
      const ok = ds.every((d) => {
        let e = d;
        vars.forEach((v, i) => (e = substRF(e, v, vals[i])));
        return e.isZero();
      });
      if (ok) return new Map(vars.map((v, i) => [v, { value: vals[i], mult: 1 }]));
    } catch (e) {
      if (isTimeout(e)) throw e;
    }
    return m;
  });
}

/** 문자마다 지수·로그 원자 하나로만 나타나면 (2ˣ, 3ʸ 처럼) 원자를 새 문자로 놓고 다항 연립방정식으로 */
function atomSubstSystem(ds, vars, steps) {
  const atomOf = new Map();
  for (const d of ds) {
    for (const P of [d.num, d.den]) {
      if (vars.some((v) => P.vars(true).has(v))) return null;
      for (const a of [...P.vars(true)].filter(isAtom)) {
        const dv = [...atomDeps(a)].filter((w) => vars.includes(w));
        if (!dv.length) continue;
        if (dv.length > 1) return null;
        const w = dv[0];
        if (atomOf.has(w) && atomOf.get(w) !== a) return null;
        atomOf.set(w, a);
      }
    }
  }
  if (atomOf.size !== vars.length) return null;
  const info = new Map();
  const names = ["u", "w", "s", "r", "p", "q"].filter((n) => !vars.includes(n));
  let k = 0;
  for (const [w, a] of atomOf) {
    const at = atoms.get(a);
    if (at.fn === "exp") {
      const cs = at.arg.isPoly() ? at.arg.num.coeffsIn(w) : [];
      if (cs.length !== 2 || !cs[0].isZero() || !cs[1].isConst()) return null;
      info.set(w, { a, kind: "exp", q: cs[1].constValue().div(at.arg.den.constValue()), base: at.base, t: names[k++] });
    } else if (at.fn === "ln" && at.arg.equals(RF.var(w))) info.set(w, { a, kind: "ln", t: names[k++] });
    else return null;
  }
  const eqs = ds.map((d) => {
    let e = d;
    for (const [, x] of info) e = e.subst(x.a, RF.var(x.t));
    return { left: e, right: RF.const(0) };
  });
  steps.push(`${[...info.values()].map((x) => `${vH(x.t)} = ${H(RF.var(x.a))}`).join(", ")} 로 놓으면 다항 연립방정식이 돼요.`);
  const res = solveEquations(eqs, null);
  steps.push(...res.steps);
  const out = [];
  for (const sol of res.solutions) {
    const m = new Map();
    let ok = true;
    for (const [w, x] of info) {
      const t0 = sol.get(x.t);
      if (!t0) return null;
      const tn = numValue(t0);
      const exact = t0.value && !t0.numericOnly && t0.value.isConst();
      if (x.kind === "exp") {
        if (!(tn > 0)) {
          ok = false;
          break;
        }
        const lnb = x.base === "e" ? RF.const(1) : lnOfConst(new Q(BigInt(x.base)));
        const lnbN = x.base === "e" ? 1 : Math.log(Number(x.base));
        m.set(w, exact ? { value: lnOfConst(t0.value.constValue()).div(lnb.mul(RF.const(x.q))), mult: 1 } : { approx: Math.log(tn) / (lnbN * x.q.toNumber()), mult: 1, numericOnly: true });
      } else m.set(w, exact ? { value: expRF("e", t0.value), mult: 1 } : { approx: Math.exp(tn), mult: 1, numericOnly: true });
    }
    if (ok) out.push(m);
  }
  steps.push("구한 값을 지수는 로그로, 로그는 지수로 되돌렸어요 (지수는 양수여야 해요).");
  return out;
}

/** 초월식이 섞인 연립방정식: 일차인 문자를 대입해서 줄이고, 한 문자만 남으면 solveOneVar */
function eliminateSystem(ds, vars, conds, range, steps) {
  const chain = [];
  let cur = ds.slice();
  let left = vars.slice();
  while (cur.length > 1) {
    let pick = null;
    cur.forEach((d, i) => {
      if (pick) return;
      const P = d.num;
      for (const w of left) {
        if (vAtomsOf(P, w).length || vAtomsOf(d.den, w).length || !d.den.isConst()) continue;
        const cs = P.coeffsIn(w);
        if (cs.length !== 2) continue;
        if (!cs[1].isConst()) continue;
        pick = { i, w, expr: new RF(cs[0].neg().scale(Q.ONE.div(cs[1].constValue()))) };
        return;
      }
    });
    if (!pick) return null;
    steps.push(`${H(cur[pick.i])} = 0 에서 ${vH(pick.w)} = ${H(pick.expr)}`);
    chain.push(pick);
    cur = cur.filter((_, j) => j !== pick.i).map((d) => substRF(d, pick.w, pick.expr));
    left = left.filter((w) => w !== pick.w);
    steps.push(`대입하면: ${cur.map((d) => `${H(d)} = 0`).join(", ")}`);
  }
  if (cur.length !== 1 || left.length !== 1) return null;
  const v = left[0];
  const one = solveOneVar(cur[0], v, conds, range);
  steps.push(...one.steps);
  let base = one.roots.map((r) => ({ v: r }));
  if (one.general.length) {
    steps.push("일반해 가운데 0 ≤ 각 &lt; 2π 인 값만 적었어요.");
    base = generalInRange(one.general).map((g) => ({ v: g.value ? { value: g.value, mult: 1 } : { approx: g.num, mult: 1, numericOnly: true } }));
  }
  const sols = [];
  for (const b of base) {
    const m = new Map([[v, b.v]]);
    for (let k = chain.length - 1; k >= 0; k--) {
      const { w, expr } = chain[k];
      let allExact = [...m.values()].every((x) => x.value && !x.numericOnly);
      if (allExact) {
        let e = expr;
        for (const [u, x] of m) e = substRF(e, u, x.value);
        m.set(w, { value: e, mult: 1 });
      } else {
        const vals = {};
        for (const [u, x] of m) vals[u] = numValue(x);
        m.set(w, { approx: expr.evalNum(vals), mult: 1, numericOnly: true });
      }
    }
    sols.push(m);
  }
  return { solutions: sols, numeric: one.numeric, identity: one.identity };
}

/**
 * 모든 방정식: eqs [{left, right}] (RF). 반환 solveEquations 와 같은 꼴 + general, numeric
 */
export function solveAny(eqs, hint, conds = [], range = null) {
  const ds = eqs.map((e) => e.left.sub(e.right));
  const allVars = [...new Set(ds.flatMap((d) => unknownsOf(d)))].sort();
  const atomic = ds.some((d) => allVars.some((v) => hasVAtoms(d, v)));
  if (ds.length === 1) {
    const d = ds[0];
    if (!atomic && !(range && allVars.length === 1)) return { ...solveEquations(eqs, hint), general: [] };
    const v = hint || (allVars.length === 1 ? allVars[0] : ["x", "y", "z", "t"].find((w) => allVars.includes(w)) || allVars[0]);
    if (!v) return { ...solveEquations(eqs, hint), general: [] };
    const r = solveOneVar(d, v, conds, range);
    return {
      steps: r.steps,
      solutions: r.roots.map((x) => new Map([[v, x]])),
      vars: [v],
      complex: r.complex,
      identity: r.identity,
      general: r.general,
      numeric: r.numeric,
      rangeIdentity: r.rangeIdentity,
    };
  }
  const steps = [];
  if (!atomic) {
    let res = null;
    let err = null;
    try {
      res = solveEquations(eqs, hint);
    } catch (e) {
      if (isTimeout(e) || !(e instanceof MathError)) throw e;
      err = e;
    }
    if (res && !res.lostApprox) return { ...res, general: [] };
    if (ds.length < allVars.length) {
      if (err) throw err;
      return { ...res, general: [] };
    }
    const nums = snapSolutions(numericSystem(ds, allVars, conds), ds, allVars);
    const merged = res ? res.solutions.slice() : [];
    for (const s of nums) {
      if (merged.some((m) => allVars.every((v) => m.get(v) && near(numValue(m.get(v)), numValue(s.get(v)))))) continue;
      merged.push(s);
    }
    const st = res ? res.steps : [];
    st.push(err ? `정확한 소거로는 끝까지 못 가서(${err.message}) 여러 시작점에서 뉴턴법으로 수치 해를 찾았어요.` : "근호로 못 쓰는 근이 있어서, 그 해는 뉴턴법으로 수치로 구했어요.");
    if (!merged.length) st.push("수치로도 실수 해를 찾지 못했어요.");
    return { steps: st, solutions: merged, vars: allVars, complex: [], general: [], numeric: true };
  }
  try {
    const as = atomSubstSystem(ds, allVars, steps);
    if (as) return { steps, solutions: as, vars: allVars, complex: [], general: [] };
  } catch (e) {
    if (isTimeout(e) || !(e instanceof MathError)) throw e;
  }
  steps.length = 0;
  let el = null;
  try {
    el = eliminateSystem(ds, allVars, conds, range, steps);
  } catch (e) {
    if (isTimeout(e) || !(e instanceof MathError || e instanceof NeedNumeric)) throw e;
    el = null;
  }
  if (el) {
    const sols = snapSolutions(el.solutions, ds, allVars);
    return { steps, solutions: sols, vars: allVars, complex: [], general: [], numeric: sols.some((m) => [...m.values()].some((x) => x.numericOnly)) };
  }
  if (ds.length < allVars.length) throw new MathError("식의 개수가 문자 개수보다 적어서 해가 하나로 정해지지 않아요.");
  steps.push("대입으로 줄일 수 없는 연립방정식이라 여러 시작점에서 뉴턴법으로 수치 해를 찾았어요.");
  const sols = snapSolutions(numericSystem(ds, allVars, conds), ds, allVars);
  if (!sols.length) steps.push("수치로도 실수 해를 찾지 못했어요.");
  return { steps, solutions: sols, vars: allVars, complex: [], general: [], numeric: true };
}

// ---------- 부등식 (한 변수): 정확한 부호표 ----------
const qArr = (P, v) => trimArr(toCoeffArray(P, v));
const evalArr = (a, x) => {
  let r = Q.ZERO;
  for (let i = a.length - 1; i >= 0; i--) r = r.mul(x).add(a[i]);
  return r;
};
const derivArr = (a) => trimArr(a.slice(1).map((c, i) => c.mul(new Q(BigInt(i + 1)))));
function mulArr(a, b) {
  if (!a.length || !b.length) return [];
  const out = Array.from({ length: a.length + b.length - 1 }, () => Q.ZERO);
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) out[i + j] = out[i + j].add(a[i].mul(b[j]));
  return trimArr(out);
}
function sturmOf(a) {
  const seq = [a, derivArr(a)];
  while (seq[seq.length - 1].length) {
    const r = divArr(seq[seq.length - 2], seq[seq.length - 1])[1];
    if (!r.length) break;
    seq.push(r.map((c) => c.neg()));
  }
  return seq.filter((p) => p.length);
}
function variationsAt(seq, x) {
  const s = seq.map((p) => evalArr(p, x).sign()).filter((t) => t !== 0);
  let c = 0;
  for (let i = 1; i < s.length; i++) if (s[i] !== s[i - 1]) c++;
  return c;
}
/** (lo, hi) 안의 서로 다른 근의 개수 (끝점은 근이 아니어야 함) */
function rootsIn(a, lo, hi) {
  if (a.length <= 1) return 0;
  const seq = sturmOf(a);
  return variationsAt(seq, lo) - variationsAt(seq, hi);
}

/** 식 E (RF) 의 부호를 "부호 질의 sg(Poly)" 로 계산하는 함수로 바꿈. 필요한 다항식을 polys 에 등록 */
function compileSign(E, v, polys) {
  const n = compilePoly(E.num, v, polys);
  const d = compilePoly(E.den, v, polys);
  if (!n || !d) return null;
  return (sg) => {
    const a = n(sg);
    const b = d(sg);
    if (Number.isNaN(a) || Number.isNaN(b) || b === 0) return NaN;
    return a * b;
  };
}
function pureIn(P, v) {
  return [...P.vars(true)].every((w) => w === v);
}
function reg(P, polys) {
  if (P.isConst()) return () => P.constValue().sign();
  const key = H(new RF(P));
  if (!polys.has(key)) polys.set(key, P);
  return (sg) => sg(key);
}
function compilePoly(P, v, polys) {
  const A = [...P.vars(true)].filter((w) => isAtom(w));
  if (A.some((a) => !atomDeps(a).has(v) || (fnOf(a) !== "abs" && fnOf(a) !== "root"))) return null;
  const absA = A.filter((a) => fnOf(a) === "abs");
  const rootA = A.filter((a) => fnOf(a) === "root");
  if (absA.length > 3 || rootA.length > 1) return null;
  if (absA.some((a) => !atoms.get(a).arg.isPoly() || !pureIn(atoms.get(a).arg.num, v))) return null;
  if (rootA.length && (atoms.get(rootA[0]).n !== 2 || !pureIn(atoms.get(rootA[0]).arg.num, v))) return null;
  const sqrtPart = (Q0) => {
    if (!rootA.length || !Q0.vars(true).has(rootA[0])) {
      if (!pureIn(Q0, v)) return null;
      return reg(Q0, polys);
    }
    const s = rootA[0];
    const Parg = atoms.get(s).arg.num;
    const cs = Q0.coeffsIn(s);
    const Ap = cs[0];
    const Bp = cs[1] || new Poly();
    if (!pureIn(Ap, v) || !pureIn(Bp, v)) return null;
    const fA = reg(Ap, polys);
    const fB = reg(Bp, polys);
    const fP = reg(Parg, polys);
    const fW = reg(Ap.mul(Ap).sub(Bp.mul(Bp).mul(Parg)), polys);
    return (sg) => {
      const p = fP(sg);
      if (p < 0) return NaN;
      const a = fA(sg);
      const b = fB(sg);
      if (b === 0 || p === 0) return a;
      if (a === 0) return b;
      if (a === b) return a;
      return a * fW(sg);
    };
  };
  if (!absA.length) {
    const f = sqrtPart(P);
    if (!f) return null;
    // 분모/분자에 근호가 없어도 근호 정의역은 따로 확인
    if (rootA.length && !P.vars(true).has(rootA[0])) return f;
    return f;
  }
  const argF = absA.map((a) => reg(atoms.get(a).arg.num.scale(Q.ONE.div(atoms.get(a).arg.den.constValue())), polys));
  const variants = [];
  for (let mask = 0; mask < 1 << absA.length; mask++) {
    let R = P;
    absA.forEach((a, i) => {
      const u = atoms.get(a).arg.num.scale(Q.ONE.div(atoms.get(a).arg.den.constValue()));
      R = R.subst(a, (mask >> i) & 1 ? u.neg() : u);
    });
    const f = sqrtPart(R);
    if (!f) return null;
    variants.push(f);
  }
  return (sg) => {
    let mask = 0;
    argF.forEach((g, i) => {
      if (g(sg) < 0) mask |= 1 << i;
    });
    return variants[mask](sg);
  };
}

const OPS = {
  "<": (s) => s < 0,
  ">": (s) => s > 0,
  "≤": (s) => s <= 0,
  "≥": (s) => s >= 0,
  "=": (s) => s === 0,
  "≠": (s) => s !== 0,
};

/** 근호 정의역 조건: √u 의 u ≥ 0 (식 안 어디에 있든) */
function rootDomain(E, v) {
  const out = [];
  for (const w of [...E.num.vars(true), ...E.den.vars(true)]) {
    if (isAtom(w) && fnOf(w) === "root" && atoms.get(w).n % 2 === 0 && atomDeps(w).has(v)) out.push({ d: atoms.get(w).arg, op: "≥" });
  }
  return out;
}

/**
 * 정확한 부등식 풀이. cons: [{ d: RF, op }]. 다항식·분수식·절댓값·√(하나) 일 때만, 아니면 null.
 * 반환 { runs, pieces, roots, steps, cert }
 */
export function exactIneq(cons, v) {
  const polys = new Map();
  const all = [...cons];
  for (const c of cons) all.push(...rootDomain(c.d, v));
  const compiled = [];
  for (const c of all) {
    const f = compileSign(c.d, v, polys);
    if (!f) return null;
    compiled.push({ f, test: OPS[c.op] });
  }
  // 등록된 다항식들의 근을 모두 포함하는 제곱 인수 없는 다항식 F
  let F = [Q.ONE];
  const arrs = new Map();
  for (const [k, P] of polys) {
    const a = qArr(P, v);
    arrs.set(k, a);
    if (a.length <= 1) continue;
    const g = gcdArr(a, derivArr(a));
    const sq = g.length > 1 ? divArr(a, g)[0] : a;
    const gg = gcdArr(F, sq);
    F = mulArr(F, gg.length > 1 ? divArr(sq, gg)[0] : sq);
    checkTime();
  }
  const FP = fromCoeffArray(F, v);
  const dec = univariateSignCells(FP, v);
  const certOK = F.length > 1 ? verifySturmCertificate(FP, v, dec) : true;
  // 근의 정확한 값
  const exactRoots = [];
  if (F.length > 1) {
    const fz = factorPoly(FP);
    for (const fac of fz.factors) {
      try {
        const r = solveUni(qArr(fac.poly, v), v);
        for (const x of r.roots) exactRoots.push(x);
      } catch (e) {
        if (isTimeout(e)) throw e;
      }
    }
  }
  const Ff = F.map((c) => c.toNumber());
  const fF = (x) => Ff.reduceRight((acc, c) => acc * x + c, 0);
  const roots = dec.roots.map((iv) => {
    const lo = iv.lo.toNumber();
    const hi = iv.hi.toNumber();
    const m = exactRoots.find((x) => {
      const n = numValue(x);
      return n >= lo - 1e-12 && n <= hi + 1e-12;
    });
    if (m && m.value && !m.numericOnly && !m.rootOf) return { value: m.value, approx: numValue(m), iv };
    let a = lo;
    let b = hi;
    let fa = fF(a);
    for (let k = 0; k < 200; k++) {
      const mid = (a + b) / 2;
      const fm = fF(mid);
      if ((fa < 0) === (fm < 0)) {
        a = mid;
        fa = fm;
      } else b = mid;
    }
    return { approx: (a + b) / 2, iv, rootOf: m?.rootOf };
  });
  // 조각: 칸0, 근0, 칸1, 근1, …
  const pieces = [];
  const truthWith = (sg) => compiled.every(({ f, test }) => {
    const s = f(sg);
    return !Number.isNaN(s) && test(s);
  });
  const definedWith = (sg) => compiled.every(({ f }) => !Number.isNaN(f(sg)));
  dec.cells.forEach((cell, i) => {
    const sgCell = (k) => evalArr(arrs.get(k), cell.sample).sign();
    pieces.push({ kind: "cell", truth: truthWith(sgCell), defined: definedWith(sgCell), sample: cell.sample });
    if (i < roots.length) {
      const { lo, hi } = roots[i].iv;
      const sgRoot = (k) => {
        const a = arrs.get(k);
        if (rootsIn(a, lo, hi) > 0) return 0;
        return evalArr(a, lo).sign();
      };
      pieces.push({ kind: "root", truth: truthWith(sgRoot), defined: definedWith(sgRoot), root: roots[i] });
    }
  });
  return { pieces, roots, cert: certOK, F: FP };
}

/** 조각들의 참/거짓 → 구간 목록 runs: [{ lo: {pt, closed}|null, hi: … }] */
function piecesToRuns(pieces) {
  const runs = [];
  let i = 0;
  while (i < pieces.length) {
    if (!pieces[i].truth) {
      i++;
      continue;
    }
    let j = i;
    while (j + 1 < pieces.length && pieces[j + 1].truth) j++;
    const lo = i === 0 ? null : pieces[i].kind === "root" ? { pt: pieces[i].root, closed: true } : { pt: pieces[i - 1].root, closed: false };
    const hi = j === pieces.length - 1 ? null : pieces[j].kind === "root" ? { pt: pieces[j].root, closed: true } : { pt: pieces[j + 1].root, closed: false };
    runs.push({ lo, hi, point: i === j && pieces[i].kind === "root" });
    i = j + 1;
  }
  return runs;
}

const ptShortH = (p) => (p.value ? H(p.value) : `${fmtNum(p.approx)}…`);
const ptShort = ptShortH;
export function runsHtml(runs, v) {
  const x = vH(v);
  if (!runs.length) return "해가 없어요.";
  if (runs.length === 1 && !runs[0].lo && !runs[0].hi) return "모든 실수";
  // 몇 개의 점만 빠진 경우
  const parts = runs.map((r) => {
    if (r.point) return `${x} = ${ptShort(r.lo.pt)}`;
    if (!r.lo) return `${x} ${r.hi.closed ? "≤" : "&lt;"} ${ptShort(r.hi.pt)}`;
    if (!r.hi) return `${x} ${r.lo.closed ? "≥" : "&gt;"} ${ptShort(r.lo.pt)}`;
    return `${ptShort(r.lo.pt)} ${r.lo.closed ? "≤" : "&lt;"} ${x} ${r.hi.closed ? "≤" : "&lt;"} ${ptShort(r.hi.pt)}`;
  });
  const holes = [];
  let onlyHoles = !runs[0].lo && !runs[runs.length - 1].hi;
  for (let i = 0; i + 1 < runs.length && onlyHoles; i++) {
    const a = runs[i].hi;
    const b = runs[i + 1].lo;
    if (!a || !b || a.closed || b.closed || a.pt !== b.pt) onlyHoles = false;
    else holes.push(a.pt);
  }
  if (onlyHoles && holes.length && runs.every((r) => !r.point)) return `${holes.map((p) => `${x} ≠ ${ptShort(p)}`).join(", ")} 인 모든 실수`;
  return parts.join(" <b>또는</b> ");
}
export function runsInterval(runs, text = false) {
  const ptShort = text ? (p) => (p.value ? rfText(p.value) : `${fmtNum(p.approx)}…`) : ptShortH;
  if (!runs.length) return "∅";
  return runs
    .map((r) => {
      if (r.point) return `{${ptShort(r.lo.pt)}}`;
      const l = r.lo ? `${r.lo.closed ? "[" : "("}${ptShort(r.lo.pt)}` : "(−∞";
      const h = r.hi ? `${ptShort(r.hi.pt)}${r.hi.closed ? "]" : ")"}` : "∞)";
      return `${l}, ${h}`;
    })
    .join(" ∪ ");
}

/** 근삿값을 간단한 정확한 수(정수, 분수, π 의 분수배)로 맞춰 봄 */
function snapValue(x, tol = 1e-10) {
  if (!isFinite(x)) return null;
  if (Math.abs(x) < tol / 10) return RF.const(0);
  for (let d = 1; d <= 12; d++) {
    const k = Math.round(x * d);
    if (Math.abs(x - k / d) < tol * (1 + Math.abs(x)) && Math.abs(k) < 1e9) return RF.const(new Q(BigInt(k), BigInt(d)));
  }
  for (let d = 1; d <= 12; d++) {
    const k = Math.round((x * d) / Math.PI);
    if (k !== 0 && Math.abs(x - (k * Math.PI) / d) < tol * (1 + Math.abs(x))) return RF.const(new Q(BigInt(k), BigInt(d))).mul(RF.var("π"));
  }
  return null;
}
function numFnRaw(rf, v, conds = []) {
  return (x) => {
    const vals = { [v]: x };
    if (!condsOK(conds, vals, 0)) return NaN;
    try {
      return rf.evalNum(vals);
    } catch {
      return NaN;
    }
  };
}

/** 수치 부등식: 근과 정의역 경계로 나눈 뒤 각 구간의 가운데에서 확인 */
function numericIneq(cons, v, conds, lo, hi) {
  const fs = cons.map((c) => ({ d: c.d, f: numFn(c.d, v, conds), raw: numFnRaw(c.d, v, conds), test: OPS[c.op] }));
  const cuts = new Map();
  for (const { f, d } of fs)
    for (const r of numericRoots(f, lo, hi)) {
      let value = snapValue(r);
      if (value) {
        try {
          if (!substRF(d, v, value).isZero()) value = null;
        } catch (e) {
          if (isTimeout(e)) throw e;
          value = null;
        }
      }
      cuts.set(r, value);
    }
  // 정의역 경계 (넘침으로 생긴 ±∞ 는 경계가 아님)
  const xs = gridPoints(lo, hi, 4000);
  const defined = (x) => fs.every(({ raw }) => !Number.isNaN(raw(x)));
  for (let i = 0; i + 1 < xs.length; i++) {
    const a = defined(xs[i]);
    const b = defined(xs[i + 1]);
    if (a !== b) {
      let p = xs[i];
      let q = xs[i + 1];
      for (let k = 0; k < 200; k++) {
        const m = (p + q) / 2;
        if (m === p || m === q) break;
        if (defined(m) === a) p = m;
        else q = m;
      }
      const x = a ? p : q;
      cuts.set(x, snapValue(x));
    }
  }
  const pts = [...cuts.keys()].sort((a, b) => a - b).filter((x, i, arr) => !i || Math.abs(x - arr[i - 1]) > 1e-9 * (1 + Math.abs(x)));
  const truthAt = (x, exactZero) =>
    fs.every(({ raw, test }) => {
      const y = raw(x);
      if (Number.isNaN(y)) return false;
      return test(exactZero || Math.abs(y) < 1e-9 * (1 + Math.abs(x)) ? 0 : Math.sign(y));
    });
  const pieces = [];
  const mids = [lo, ...pts, hi];
  for (let i = 0; i <= pts.length; i++) {
    const a = mids[i];
    const b = mids[i + 1];
    const m = i === 0 && !isFinite(lo) ? b - 1 : i === pts.length && !isFinite(hi) ? a + 1 : (a + b) / 2;
    pieces.push({ kind: "cell", truth: truthAt(m) });
    if (i < pts.length) {
      const value = cuts.get(pts[i]);
      pieces.push({ kind: "root", truth: truthAt(pts[i]), root: value ? { value, approx: pts[i] } : { approx: pts[i] } });
    }
  }
  return pieces;
}

/** 지수·로그 하나만 있는 부등식: t = (원자) 로 놓고 정확히 푼 뒤, 증가/감소함수로 되돌림 */
function monoIneq(cons, v, steps) {
  const allA = new Set();
  for (const c of cons) for (const a of [...vAtomsOf(c.d.num, v), ...vAtomsOf(c.d.den, v)]) allA.add(a);
  if (allA.size !== 1) return null;
  const a = [...allA][0];
  const at = atoms.get(a);
  // ln(x) 의 정의역 조건 x > 0 은 되돌릴 때 저절로 들어감
  if (at.fn === "ln") cons = cons.filter((c) => !(c.op === ">" && c.d.equals(at.arg)));
  if (cons.some((c) => c.d.num.vars(true).has(v) || c.d.den.vars(true).has(v))) return null;
  let kind;
  let q = null;
  if (at.fn === "exp") {
    const arg = at.arg;
    if (!arg.isPoly()) return null;
    const cs = arg.num.coeffsIn(v);
    if (cs.length !== 2 || !cs[0].isZero() || !cs[1].isConst() || !pureIn(arg.num, v)) return null;
    q = cs[1].constValue().div(arg.den.constValue());
    kind = "exp";
  } else if (at.fn === "ln" && at.arg.equals(RF.var(v))) kind = "ln";
  else return null;
  const tn = v === "t" ? "u" : "t";
  const tc = cons.map((c) => ({ d: c.d.subst(a, RF.var(tn)), op: c.op }));
  if (kind === "exp") tc.push({ d: RF.var(tn), op: ">" });
  if (tc.some((c) => unknownsOf(c.d).some((w) => w !== tn))) return null;
  const ex = exactIneq(tc, tn);
  if (!ex) return null;
  const truns = piecesToRuns(ex.pieces);
  const inc = kind === "ln" || q.sign() > 0;
  const lnbNum = at.base === "e" || kind === "ln" ? 1 : Math.log(Number(at.base));
  const lnb = at.base === "e" || kind === "ln" ? RF.const(1) : lnOfConst(new Q(BigInt(at.base)));
  const mapPt = (p) => {
    if (kind === "exp") {
      if (p.value ? p.value.isZero() : p.approx === 0) return null;
      const approx = Math.log(p.approx ?? p.value.evalNum({})) / (lnbNum * q.toNumber());
      if (p.value && p.value.isConst() && p.value.constValue().sign() > 0) return { value: lnOfConst(p.value.constValue()).div(lnb.mul(RF.const(q))), approx };
      return { approx };
    }
    const approx = Math.exp(p.approx ?? p.value.evalNum({}));
    if (p.value && p.value.isConst()) return { value: expRF("e", p.value), approx };
    return { approx };
  };
  const mapEnd = (end, side) => {
    // side: 이 끝이 t 쪽에서 "lo" 인지 "hi" 인지
    if (!end) {
      if (kind === "ln" && side === "lo") return { pt: { value: RF.const(0), approx: 0 }, closed: false };
      return null;
    }
    const pt = mapPt(end.pt);
    return pt ? { pt, closed: end.closed } : null;
  };
  const runs = truns.map((r) => {
    const lo = mapEnd(r.lo, "lo");
    const hi = mapEnd(r.hi, "hi");
    return inc ? { lo, hi, point: r.point } : { lo: hi, hi: lo, point: r.point };
  });
  if (!inc) runs.reverse();
  steps.push(`${tn} = ${H(RF.var(a))} 로 놓으면${kind === "exp" ? ` (${tn} &gt; 0)` : ""}: ${tc.slice(0, cons.length).map((c) => `${H(c.d)} ${c.op === "<" ? "&lt;" : c.op === ">" ? "&gt;" : c.op} 0`).join(", ")}`);
  steps.push(`이 부등식의 해는 ${runsHtml(truns, tn)}`);
  steps.push(`${H(RF.var(a))} 는 ${inc ? "증가" : "감소"}함수라서 ${inc ? "부등호 방향 그대로" : "부등호 방향을 뒤집어"} ${vH(v)} 로 되돌려요.`);
  return { runs, cert: ex.cert };
}

/**
 * 한 변수 부등식(연립 가능). cons: [{ d: RF, op }], conds: 정의역
 * 반환 { steps, html, interval, exact, numeric, runs, allTrue }
 */
export function solveIneqOneVar(cons, v, conds = [], range = null) {
  const steps = [];
  const ex = exactIneq(cons, v);
  if (ex) {
    const crit = ex.roots;
    if (crit.length) steps.push(`부호가 바뀔 수 있는 점(분자·분모의 근, 절댓값 안·근호 안이 0 이 되는 점): ${crit.map((r) => `${vH(v)} = ${ptShort(r)}`).join(", ")}`);
    else steps.push("부호가 바뀌는 점이 없어요. 한 점에서만 확인하면 돼요.");
    if (ex.pieces.length <= 25) {
      const rows = ex.pieces.map((p, i) => {
        const where =
          p.kind === "root"
            ? `${vH(v)} = ${ptShort(p.root)}`
            : i === 0
              ? ex.pieces.length === 1
                ? "모든 실수"
                : `${vH(v)} &lt; ${ptShort(ex.pieces[1].root)}`
              : i === ex.pieces.length - 1
                ? `${vH(v)} &gt; ${ptShort(ex.pieces[i - 1].root)}`
                : `${ptShort(ex.pieces[i - 1].root)} &lt; ${vH(v)} &lt; ${ptShort(ex.pieces[i + 1].root)}`;
        return `${where}: ${!p.defined ? "정의되지 않음" : p.truth ? "✓ 성립" : "✗"}`;
      });
      steps.push("부호표: " + rows.join(" · "));
    }
    const runs = piecesToRuns(ex.pieces);
    steps.push(ex.cert ? "Sturm 수열로 근을 겹치지 않는 유리수 구간에 가두고, 구간마다 유리수 점에서 정확한 부호를 계산했어요 (커널 재검증)." : "근을 유리수 구간에 가두어 정확한 부호를 계산했어요.");
    const definedEverywhere = ex.pieces.every((p) => p.defined);
    return {
      steps,
      runs,
      html: runsHtml(runs, v),
      interval: runsInterval(runs), text: runsInterval(runs, true),
      exact: true,
      numeric: false,
      allTrue: ex.pieces.every((p) => p.truth || !p.defined),
      allTrueStrict: ex.pieces.every((p) => p.truth),
      definedEverywhere,
      counter: ex.pieces.find((p) => p.defined && !p.truth),
    };
  }
  const mono = monoIneq(cons, v, steps);
  if (mono) return { steps, runs: mono.runs, html: runsHtml(mono.runs, v), interval: runsInterval(mono.runs), text: runsInterval(mono.runs, true), exact: true, numeric: false };
  steps.length = 0;
  const trig = cons.some((c) => A_has(c.d, v, ["sin", "cos"])) && !cons.some((c) => c.d.num.vars(true).has(v) || c.d.den.vars(true).has(v));
  const finite = !!range || trig;
  const [lo, hi] = parseRange(range, trig ? [0, 2 * Math.PI] : [-1e6, 1e6]);
  const pieces = numericIneq(cons, v, conds, lo, hi);
  let runs = piecesToRuns(pieces);
  if (finite) {
    runs = runs.map((r) => ({
      ...r,
      lo: r.lo || { pt: { approx: lo, value: rangeValue(range, "lo", trig) }, closed: true },
      hi: r.hi || { pt: { approx: hi, value: rangeValue(range, "hi", trig) }, closed: true },
    }));
  }
  steps.push(`정확한 부호표를 만들 수 없는 식이라 ${finite ? rangeText(v, lo, hi) + " 에서 " : ""}수치로 근과 정의역 경계를 찾고, 그 사이 구간마다 확인했어요. … 이 붙은 끝점은 근삿값이에요.`);
  if (trig && !range) steps.push("삼각함수는 주기가 있어서 한 바퀴(0 ≤ x ≤ 2π)만 보여요. 범위를 바꾸려면 끝에 , x = -10..10 처럼 써 주세요.");
  return { steps, runs, html: runsHtml(runs, v), interval: runsInterval(runs), text: runsInterval(runs, true), exact: false, numeric: true };
}
function rangeValue(range, which, trig) {
  if (range && range[which + "RF"]) return range[which + "RF"];
  if (!range && trig) return which === "lo" ? RF.const(0) : RF.const(2).mul(RF.var("π"));
  return null;
}
