// Exact Sturm root isolation over Q(alpha), where alpha is a certified real algebraic root.
import { Q, MathError } from "./rational.js";
import { Poly, fromCoeffArray } from "./poly.js";
import { signAtAlgebraicRoot, verifyAlgebraicRoot, refineAlgebraicRoot, compareAlgebraicRoots } from "./algebraic.js";

const trim = (a) => {
  while (a.length && a[a.length - 1].isZero()) a.pop();
  return a;
};
const add = (a, b) => trim(Array.from({ length: Math.max(a.length, b.length) }, (_, i) =>
  (a[i] || Q.ZERO).add(b[i] || Q.ZERO)));
const neg = (a) => a.map((x) => x.neg());
const sub = (a, b) => add(a, neg(b));
const mul = (a, b) => {
  if (!a.length || !b.length) return [];
  const out = Array.from({ length: a.length + b.length - 1 }, () => Q.ZERO);
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++)
    out[i + j] = out[i + j].add(a[i].mul(b[j]));
  return trim(out);
};
function divRem(a, b) {
  a = trim(a.slice()); b = trim(b.slice());
  if (!b.length) throw new MathError("대수적 계수 다항식의 0 나눗셈이에요.");
  const q = Array.from({ length: Math.max(0, a.length - b.length + 1) }, () => Q.ZERO);
  while (a.length >= b.length && a.length) {
    const k = a.length - b.length;
    const c = a[a.length - 1].div(b[b.length - 1]);
    q[k] = c;
    for (let i = 0; i < b.length; i++) a[i + k] = a[i + k].sub(c.mul(b[i]));
    trim(a);
  }
  return { q: trim(q), r: a };
}
function extendedGcd(a, b) {
  let oldR = trim(a.slice()), r = trim(b.slice());
  let oldS = [Q.ONE], s = [];
  while (r.length) {
    const { q, r: rem } = divRem(oldR, r);
    [oldR, r] = [r, rem];
    [oldS, s] = [s, sub(oldS, mul(q, s))];
  }
  if (!oldR.length) return { gcd: [], inverse: [] };
  const lc = oldR[oldR.length - 1];
  return { gcd: oldR.map((x) => x.div(lc)), inverse: oldS.map((x) => x.div(lc)) };
}
function intervalAdd(a, b) {
  return { lo: a.lo.add(b.lo), hi: a.hi.add(b.hi) };
}
function intervalMul(a, b) {
  const xs = [a.lo.mul(b.lo), a.lo.mul(b.hi), a.hi.mul(b.lo), a.hi.mul(b.hi)];
  return {
    lo: xs.reduce((m, x) => x.cmp(m) < 0 ? x : m),
    hi: xs.reduce((m, x) => x.cmp(m) > 0 ? x : m),
  };
}
function evaluateInterval(coeffs, interval) {
  let out = { lo: Q.ZERO, hi: Q.ZERO };
  for (let i = coeffs.length - 1; i >= 0; i--) {
    out = intervalMul(out, interval);
    out = intervalAdd(out, { lo: coeffs[i], hi: coeffs[i] });
  }
  return out;
}

/** Ordered rational function field at the selected real root alpha. */
export class AlgebraicField {
  constructor(root) {
    if (!verifyAlgebraicRoot(root)) throw new MathError("검증된 대수적 기저근이 필요해요.");
    this.root = root;
    this.variable = root.variable;
    this.modulus = root.polynomial.coeffsIn(root.variable).map((p) => p.constValue());
    this.modulus = trim(this.modulus);
  }
  reduce(a) {
    a = trim(a.slice());
    if (this.modulus.length <= 1) throw new MathError("대수적 수체의 차수가 올바르지 않아요.");
    return divRem(a, this.modulus).r;
  }
  element(poly) {
    if (poly instanceof Poly) {
      if ([...poly.vars(true)].some((v) => v !== this.variable))
        throw new MathError("기저 변수 이외의 문자가 계수에 들어 있어요.");
      return this.reduce(poly.coeffsIn(this.variable).map((p) => p.constValue()));
    }
    return this.reduce(Array.isArray(poly) ? poly : [Q.of(poly)]);
  }
  add(a, b) { return this.reduce(add(this.element(a), this.element(b))); }
  neg(a) { return this.reduce(neg(this.element(a))); }
  sub(a, b) { return this.add(a, this.neg(b)); }
  mul(a, b) { return this.reduce(mul(this.element(a), this.element(b))); }
  sign(a) {
    const p = fromCoeffArray(this.reduce(this.element(a)), this.variable);
    const sign = signAtAlgebraicRoot(this.root, p);
    if (sign === null) throw new MathError("대수적 계수의 부호를 판정하지 못했어요.");
    return sign;
  }
  isZero(a) { return this.sign(a) === 0; }
  inverse(a) {
    a = this.element(a);
    if (this.sign(a) === 0) throw new MathError("0인 대수적 계수는 역수가 없어요.");
    // Remove irrelevant conjugate factors, including repeated copies, until
    // the modulus is coprime to a at the selected real embedding.
    for (let i = 0; i <= this.modulus.length; i++) {
      const g = extendedGcd(this.modulus, a).gcd;
      if (g.length <= 1) break;
      const rootOfGcd = this.sign(g);
      if (rootOfGcd === 0) throw new MathError("0인 대수적 계수는 역수가 없어요.");
      const quotient = divRem(this.modulus, g);
      if (quotient.r.length || quotient.q.length >= this.modulus.length)
        throw new MathError("대수적 계수체의 모듈러 축약에 실패했어요.");
      this.modulus = quotient.q;
      if (i === this.modulus.length) throw new MathError("대수적 계수체의 공액 인수를 제거하지 못했어요.");
    }
    const eg = extendedGcd(a, this.modulus);
    if (eg.gcd.length !== 1 || !eg.gcd[0].isOne())
      throw new MathError("대수적 계수의 역수를 구성하지 못했어요.");
    return this.reduce(eg.inverse);
  }
  div(a, b) { return this.mul(a, this.inverse(b)); }
  interval(a, maxRefinements = 256) {
    const coeffs = this.reduce(this.element(a));
    let root = this.root;
    for (let i = 0; i < maxRefinements; i++) {
      const range = evaluateInterval(coeffs, { lo: root.lo, hi: root.hi });
      if (range.lo.sign() > 0 || range.hi.sign() < 0 || this.sign(coeffs) === 0)
        return { range, root };
      root = refineAlgebraicRoot(root);
    }
    return { range: evaluateInterval(coeffs, { lo: root.lo, hi: root.hi }), root };
  }
}

const trimField = (a, F) => {
  while (a.length && F.isZero(a[a.length - 1])) a.pop();
  return a;
};
const addField = (a, b, F) => trimField(Array.from({ length: Math.max(a.length, b.length) }, (_, i) =>
  F.add(a[i] || [], b[i] || [])), F);
const negField = (a, F) => a.map((x) => F.neg(x));
const subField = (a, b, F) => addField(a, negField(b, F), F);
const mulField = (a, b, F) => {
  if (!a.length || !b.length) return [];
  const out = Array.from({ length: a.length + b.length - 1 }, () => []);
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++)
    out[i + j] = F.add(out[i + j], F.mul(a[i], b[j]));
  return trimField(out, F);
};
function divRemField(a, b, F) {
  a = trimField(a.slice(), F); b = trimField(b.slice(), F);
  if (!b.length) throw new MathError("대수적 계수 다항식의 0 나눗셈이에요.");
  const q = Array.from({ length: Math.max(0, a.length - b.length + 1) }, () => []);
  while (a.length >= b.length && a.length) {
    const k = a.length - b.length;
    const c = F.div(a[a.length - 1], b[b.length - 1]);
    q[k] = c;
    for (let i = 0; i < b.length; i++) a[i + k] = F.sub(a[i + k], F.mul(c, b[i]));
    trimField(a, F);
  }
  return { q: trimField(q, F), r: a };
}
function derivativeField(a, F) {
  return trimField(a.slice(1).map((c, i) => F.mul(c, [new Q(BigInt(i + 1))])), F);
}
function evaluateField(a, x, F) {
  let out = [];
  for (let i = a.length - 1; i >= 0; i--) out = F.add(F.mul(out, x), a[i]);
  return out;
}
function variations(signs) {
  const s = signs.filter((x) => x !== 0);
  let n = 0;
  for (let i = 1; i < s.length; i++) if (s[i] !== s[i - 1]) n++;
  return n;
}
function sturmField(coefficients, F) {
  const p = trimField(coefficients.slice(), F);
  if (!p.length) return [p];
  const dp = derivativeField(p, F);
  if (!dp.length) return [p];
  const seq = [p, dp];
  while (seq[seq.length - 1].length) {
    const rem = divRemField(seq[seq.length - 2], seq[seq.length - 1], F).r;
    if (!rem.length) break;
    seq.push(negField(rem, F));
    if (seq.length > p.length + 1) throw new MathError("대수적 계수 Sturm 수열이 비정상적으로 길어요.");
  }
  return seq;
}
function variationAtField(seq, x, F) {
  return variations(seq.map((p) => F.sign(evaluateField(p, [x], F))));
}
function variationInfinityField(seq, positive, F) {
  return variations(seq.map((p) => {
    if (!p.length) return 0;
    const s = F.sign(p[p.length - 1]);
    return positive || (p.length - 1) % 2 === 0 ? s : -s;
  }));
}
function chooseSplitField(p, lo, hi, F) {
  const degree = p.length - 1;
  for (let den = 2; den <= degree + 3; den++) {
    for (let num = 1; num < den; num++) {
      const x = lo.add(hi.sub(lo).mul(new Q(BigInt(num), BigInt(den))));
      if (F.sign(evaluateField(p, [x], F)) !== 0) return x;
    }
  }
  throw new MathError("대수적 계수 근 격리를 위한 분할점을 찾지 못했어요.");
}
function countOpenField(seq, p, lo, hi, F) {
  if (F.sign(evaluateField(p, [lo], F)) === 0 || F.sign(evaluateField(p, [hi], F)) === 0)
    throw new MathError("근 격리 구간 끝점은 근이 아니어야 해요.");
  return variationAtField(seq, lo, F) - variationAtField(seq, hi, F);
}
function rootBoundField(p, F, maxRefinements) {
  let root = F.root;
  for (let i = 0; i < maxRefinements; i++) {
    const lead = evaluateInterval(F.element(p[p.length - 1]), { lo: root.lo, hi: root.hi });
    if (lead.lo.sign() > 0 || lead.hi.sign() < 0) break;
    root = refineAlgebraicRoot(root);
  }
  const lead = evaluateInterval(F.element(p[p.length - 1]), { lo: root.lo, hi: root.hi });
  if (lead.lo.sign() <= 0 && lead.hi.sign() >= 0)
    throw new MathError("최고차항 계수의 부호를 구간으로 분리하지 못했어요.");
  let max = Q.ZERO;
  for (let i = 0; i < p.length - 1; i++) {
    const range = evaluateInterval(F.element(p[i]), { lo: root.lo, hi: root.hi });
    const absMax = [range.lo.abs(), range.hi.abs()].reduce((a, b) => a.cmp(b) >= 0 ? a : b);
    const absMinLead = lead.lo.sign() > 0 ? lead.lo : lead.hi.neg();
    const ratio = absMax.div(absMinLead);
    if (ratio.cmp(max) > 0) max = ratio;
  }
  return { bound: new Q((max.n + max.d - 1n) / max.d + 1n), root };
}

/** Isolate all distinct real roots of f(alpha,y) using Sturm over Q(alpha). */
export function isolateAlgebraicFiberRoots(poly, baseRoot, baseVariable, liftVariable, options = {}) {
  if (!(poly instanceof Poly) || !verifyAlgebraicRoot(baseRoot) ||
      baseRoot.variable !== baseVariable ||
      [...poly.vars(true)].some((v) => v !== baseVariable && v !== liftVariable))
    throw new MathError("대수적 섬유 근 격리 입력이 올바르지 않아요.");
  const F = new AlgebraicField(baseRoot);
  const coefficients = poly.coeffsIn(liftVariable).map((c) => F.element(c));
  trimField(coefficients, F);
  if (!coefficients.length) return { baseRoot, baseVariable, liftVariable, coefficients, roots: [], cells: [], zero: true };
  const seq = sturmField(coefficients, F);
  if (coefficients.length === 1) {
    const sign = F.sign(coefficients[0]);
    return {
      baseRoot, baseVariable, liftVariable, coefficients, roots: [],
      cells: [{ left: null, right: null, sample: Q.ZERO, sign }], zero: false,
    };
  }
  const maxRefinements = options.maxRefinements ?? 256;
  const { bound } = rootBoundField(coefficients, F, maxRefinements);
  const lo = bound.neg(), hi = bound;
  const roots = [];
  const isolate = (a, b, count, depth) => {
    if (!count) return;
    if (count === 1) {
      roots.push({ lo: a, hi: b, coefficients, baseRoot, baseVariable, liftVariable });
      return;
    }
    if (depth >= (options.maxDepth ?? 128))
      throw new MathError("대수적 섬유의 실근을 충분히 분리하지 못했어요.");
    const mid = chooseSplitField(coefficients, a, b, F);
    const left = countOpenField(seq, coefficients, a, mid, F);
    const right = countOpenField(seq, coefficients, mid, b, F);
    if (left + right !== count) throw new MathError("대수적 계수 Sturm 근 개수 검증에 실패했어요.");
    isolate(a, mid, left, depth + 1);
    isolate(mid, b, right, depth + 1);
  };
  const total = variationInfinityField(seq, false, F) - variationInfinityField(seq, true, F);
  isolate(lo, hi, total, 0);
  roots.sort((a, b) => a.lo.cmp(b.lo));
  const cells = [];
  const first = lo.sub(Q.ONE);
  cells.push({ left: null, right: roots[0]?.lo || null, sample: first,
    sign: F.sign(evaluateField(coefficients, [first], F)) });
  for (let i = 0; i + 1 < roots.length; i++) {
    const sample = roots[i].hi.add(roots[i + 1].lo).div(new Q(2n));
    cells.push({ left: roots[i].hi, right: roots[i + 1].lo, sample,
      sign: F.sign(evaluateField(coefficients, [sample], F)) });
  }
  if (roots.length) {
    const last = hi.add(Q.ONE);
    cells.push({ left: roots[roots.length - 1].hi, right: null, sample: last,
      sign: F.sign(evaluateField(coefficients, [last], F)) });
  }
  return { baseRoot, baseVariable, liftVariable, coefficients, roots, cells, zero: false };
}

/** Kernel verification: recompute the complete algebraic-coefficient Sturm decomposition. */
export function verifyAlgebraicFiberSturmCertificate(cert) {
  try {
    if (!cert || cert.type !== "algebraic-fiber-sturm") return false;
    const expected = isolateAlgebraicFiberRoots(
      cert.poly, cert.baseRoot, cert.baseVariable, cert.liftVariable, cert.options || {},
    );
    if (expected.zero !== cert.decomposition?.zero ||
        expected.roots.length !== cert.decomposition.roots?.length ||
        expected.cells.length !== cert.decomposition.cells?.length) return false;
    for (let i = 0; i < expected.roots.length; i++) {
      const a = expected.roots[i], b = cert.decomposition.roots[i];
      if (!b || a.lo.cmp(b.lo) !== 0 || a.hi.cmp(b.hi) !== 0) return false;
    }
    for (let i = 0; i < expected.cells.length; i++) {
      const a = expected.cells[i], b = cert.decomposition.cells[i];
      if (!b || a.sign !== b.sign ||
          (a.sample ? !(b.sample instanceof Q) || a.sample.cmp(b.sample) !== 0 : b.sample !== undefined) ||
          (a.left ? !(b.left instanceof Q) || a.left.cmp(b.left) !== 0 : b.left !== null) ||
          (a.right ? !(b.right instanceof Q) || a.right.cmp(b.right) !== 0 : b.right !== null)) return false;
    }
    return true;
  } catch { return false; }
}


function gcdField(a, b, F) {
  a = trimField(a.slice(), F);
  b = trimField(b.slice(), F);
  while (b.length) {
    const r = divRemField(a, b, F).r;
    a = b;
    b = r;
  }
  if (!a.length) return [];
  const leadInv = F.inverse(a[a.length - 1]);
  return a.map((c) => F.mul(c, leadInv));
}
function countRootsInIntervalField(poly, lo, hi, F) {
  if (lo.cmp(hi) >= 0) return 0;
  const seq = sturmField(poly, F);
  if (F.sign(evaluateField(poly, [lo], F)) === 0 ||
      F.sign(evaluateField(poly, [hi], F)) === 0) return -1;
  return countOpenField(seq, poly, lo, hi, F);
}
function refineFiberRoot(root, F) {
  const p = root.coefficients;
  const mid = chooseSplitField(p, root.lo, root.hi, F);
  const seq = sturmField(p, F);
  const left = countOpenField(seq, p, root.lo, mid, F);
  if (left === 1) return { ...root, hi: mid };
  if (left === 0 && countOpenField(seq, p, mid, root.hi, F) === 1)
    return { ...root, lo: mid };
  throw new MathError("대수적 섬유 근 구간을 세분화하지 못했어요.");
}

/** Compare two roots in the same algebraic coefficient field. */
export function compareAlgebraicFiberRoots(a, b, maxRefinements = 256) {
  try {
    if (!a || !b || a.liftVariable !== b.liftVariable ||
        compareAlgebraicRoots(a.baseRoot, b.baseRoot) !== 0) return null;
    const F = new AlgebraicField(a.baseRoot);
    const common = gcdField(a.coefficients, b.coefficients, F);
    if (common.length > 1) {
      const lo = a.lo.cmp(b.lo) > 0 ? a.lo : b.lo;
      const hi = a.hi.cmp(b.hi) < 0 ? a.hi : b.hi;
      if (lo.cmp(hi) < 0 && countRootsInIntervalField(common, lo, hi, F) === 1) return 0;
    }
    let x = a, y = b;
    for (let i = 0; i < maxRefinements; i++) {
      if (x.hi.cmp(y.lo) <= 0) return -1;
      if (y.hi.cmp(x.lo) <= 0) return 1;
      if (x.hi.sub(x.lo).cmp(y.hi.sub(y.lo)) >= 0) x = refineFiberRoot(x, F);
      else y = refineFiberRoot(y, F);
    }
    return null;
  } catch { return null; }
}

/** Determine sign of q(alpha,beta) for beta represented by a fiber root. */
export function signAtAlgebraicFiberRoot(root, target, maxRefinements = 256) {
  try {
    if (!root || !(target instanceof Poly)) return null;
    const F = new AlgebraicField(root.baseRoot);
    const q = trimField(target.coeffsIn(root.liftVariable).map((c) => F.element(c)), F);
    if (!q.length) return 0;
    const common = gcdField(root.coefficients, q, F);
    if (common.length > 1 &&
        countRootsInIntervalField(common, root.lo, root.hi, F) === 1) return 0;
    let currentRoot = root;
    let currentBase = root.baseRoot;
    for (let i = 0; i < maxRefinements; i++) {
      const yRange = { lo: currentRoot.lo, hi: currentRoot.hi };
      let range = { lo: Q.ZERO, hi: Q.ZERO };
      for (let j = q.length - 1; j >= 0; j--) {
        const coeff = q[j];
        let coeffRange;
        if (F.sign(coeff) === 0) coeffRange = { lo: Q.ZERO, hi: Q.ZERO };
        else coeffRange = evaluateInterval(coeff, { lo: currentBase.lo, hi: currentBase.hi });
        range = intervalMul(range, yRange);
        range = intervalAdd(range, coeffRange);
      }
      if (range.lo.sign() > 0) return 1;
      if (range.hi.sign() < 0) return -1;
      currentBase = refineAlgebraicRoot(currentBase);
      currentRoot = refineFiberRoot(currentRoot, F);
    }
    return null;
  } catch { return null; }
}


/** Refine a certified algebraic fiber root once without changing its exact value. */
export function refineAlgebraicFiberRoot(root) {
  const F = new AlgebraicField(root.baseRoot);
  return refineFiberRoot(root, F);
}

/** Return an ordered list of distinct fiber roots with pairwise disjoint intervals. */
export function orderAlgebraicFiberRoots(roots, maxRefinements = 256) {
  const sorted = [];
  for (const root of roots) {
    let inserted = false;
    for (let i = 0; i < sorted.length; i++) {
      const cmp = compareAlgebraicFiberRoots(root, sorted[i], maxRefinements);
      if (cmp === null) throw new MathError("대수적 섬유 근의 순서를 판정하지 못했어요.");
      if (cmp === 0) { inserted = true; break; }
      if (cmp < 0) { sorted.splice(i, 0, root); inserted = true; break; }
    }
    if (!inserted) sorted.push(root);
  }
  for (let i = 0; i + 1 < sorted.length; i++) {
    let left = sorted[i], right = sorted[i + 1], separated = false;
    for (let j = 0; j < maxRefinements; j++) {
      if (left.hi.cmp(right.lo) < 0) { separated = true; break; }
      if (left.hi.sub(left.lo).cmp(right.hi.sub(right.lo)) >= 0)
        left = refineAlgebraicFiberRoot(left);
      else right = refineAlgebraicFiberRoot(right);
    }
    if (!separated && left.hi.cmp(right.lo) < 0) separated = true;
    if (!separated) throw new MathError("서로 다른 섬유 근의 구간을 분리하지 못했어요.");
    sorted[i] = left;
    sorted[i + 1] = right;
  }
  return sorted;
}
