// Exact real algebraic numbers represented by a rational polynomial and
// a rational isolating interval. No floating-point arithmetic is used.
import { Q, MathError } from "./rational.js";
import { sturmSequence, univariateSignCells } from "./real.js";
import { Poly } from "./poly.js";

const trim = (a) => {
  while (a.length && a[a.length - 1].isZero()) a.pop();
  return a;
};
const neg = (a) => a.map((x) => x.neg());
function divRem(a, b) {
  if (!b.length) throw new MathError("0 다항식으로 나눌 수 없어요.");
  const r = a.slice();
  const q = Array.from({ length: Math.max(0, a.length - b.length + 1) }, () => Q.ZERO);
  while (r.length >= b.length && r.length) {
    const k = r.length - b.length;
    const c = r[r.length - 1].div(b[b.length - 1]);
    q[k] = c;
    for (let i = 0; i < b.length; i++) r[i + k] = r[i + k].sub(c.mul(b[i]));
    trim(r);
  }
  return { quotient: trim(q), remainder: r };
}
function gcdPoly(a, b) {
  a = trim(a.slice());
  b = trim(b.slice());
  while (b.length) [a, b] = [b, divRem(a, b).remainder];
  if (!a.length) return [];
  return a.map((c) => c.div(a[a.length - 1]));
}
const evaluate = (p, x) => {
  let y = Q.ZERO;
  for (let i = p.length - 1; i >= 0; i--) y = y.mul(x).add(p[i]);
  return y;
};
const variation = (signs) => {
  const s = signs.filter((x) => x !== 0);
  let n = 0;
  for (let i = 1; i < s.length; i++) if (s[i] !== s[i - 1]) n++;
  return n;
};
const variationsAt = (seq, x) => variation(seq.map((p) => evaluate(p, x).sign()));
function countRootsOpen(p, lo, hi) {
  if (evaluate(p, lo).isZero() || evaluate(p, hi).isZero()) return -1;
  const seq = sturmSequenceFromCoefficients(p);
  return variationsAt(seq, lo) - variationsAt(seq, hi);
}
function sturmSequenceFromCoefficients(coefficients) {
  const p = trim(coefficients.slice());
  if (!p.length) return [p];
  const derivative = trim(p.slice(1).map((c, i) => c.mul(new Q(BigInt(i + 1)))));
  if (!derivative.length) return [p];
  const seq = [p, derivative];
  while (seq[seq.length - 1].length) {
    const r = divRem(seq[seq.length - 2], seq[seq.length - 1]).remainder;
    if (!r.length) break;
    seq.push(neg(r));
  }
  return seq;
}
function coefficients(poly, variable) {
  return trim(poly.coeffsIn(variable).map((c) => c.constValue()));
}
function intervalAdd(a, b) {
  return { lo: a.lo.add(b.lo), hi: a.hi.add(b.hi) };
}
function intervalMul(a, b) {
  const xs = [a.lo.mul(b.lo), a.lo.mul(b.hi), a.hi.mul(b.lo), a.hi.mul(b.hi)];
  return { lo: xs.reduce((m, x) => x.cmp(m) < 0 ? x : m),
    hi: xs.reduce((m, x) => x.cmp(m) > 0 ? x : m) };
}
function evaluateInterval(p, interval) {
  let out = { lo: Q.ZERO, hi: Q.ZERO };
  for (let i = p.length - 1; i >= 0; i--) {
    out = intervalMul(out, interval);
    out = intervalAdd(out, { lo: p[i], hi: p[i] });
  }
  return out;
}
function hasRootInClosedInterval(p, lo, hi) {
  if (!p.length || lo.cmp(hi) > 0) return false;
  if (evaluate(p, lo).isZero() || evaluate(p, hi).isZero()) return true;
  return countRootsOpen(p, lo, hi) > 0;
}
function validateRoot(root) {
  if (!root || typeof root.variable !== "string" || !root.variable ||
      !(root.polynomial?.coeffsIn) || !(root.lo instanceof Q) || !(root.hi instanceof Q) ||
      root.lo.cmp(root.hi) >= 0) return false;
  const p = coefficients(root.polynomial, root.variable);
  return p.length > 1 && countRootsOpen(p, root.lo, root.hi) === 1;
}
function refineRoot(root) {
  const p = coefficients(root.polynomial, root.variable);
  const degree = p.length - 1;
  for (let den = 2; den <= degree + 3; den++) {
    for (let num = 1; num < den; num++) {
      const mid = root.lo.add(root.hi.sub(root.lo).mul(new Q(BigInt(num), BigInt(den))));
      if (evaluate(p, mid).isZero()) continue;
      const left = countRootsOpen(p, root.lo, mid);
      if (left === 1) return { ...root, hi: mid };
      if (left === 0 && countRootsOpen(p, mid, root.hi) === 1) return { ...root, lo: mid };
    }
  }
  throw new MathError("대수적 근 구간 세분화에 실패했어요.");
}

/** Build an exact real-root descriptor from a polynomial and rational interval. */
export function algebraicRoot(polynomial, variable, lo, hi) {
  const root = { polynomial, variable, lo: Q.of(lo), hi: Q.of(hi) };
  if (!validateRoot(root)) throw new MathError("구간에 다항식의 실근이 정확히 하나 있어야 해요.");
  return root;
}

/** Convert a verified Sturm decomposition into exact algebraic-root descriptors. */
export function algebraicRoots(poly, variable, decomposition) {
  if (!decomposition || decomposition.variable !== variable ||
      !Array.isArray(decomposition.roots)) throw new MathError("올바른 Sturm 근 분해가 필요해요.");
  return decomposition.roots.map(({ lo, hi }) => algebraicRoot(poly, variable, lo, hi));
}

/** Verify the polynomial/interval representation independently. */
export function verifyAlgebraicRoot(root) {
  try { return validateRoot(root); } catch { return false; }
}

/**
 * Determine sign(q(alpha)) exactly, where alpha is the unique root in root.
 * A polynomial gcd detects the zero case; rational interval evaluation and
 * Sturm-guided refinement determine either strict sign without approximations.
 */
export function signAtAlgebraicRoot(root, target, maxRefinements = 256) {
  if (!validateRoot(root) || !target?.coeffsIn || target.vars(true).size > 1 ||
      [...target.vars(true)].some((v) => v !== root.variable)) return null;
  const p = coefficients(root.polynomial, root.variable);
  const q = coefficients(target, root.variable);
  if (!q.length) return 0;
  const common = gcdPoly(p, q);
  if (common.length > 1 && hasRootInClosedInterval(common, root.lo, root.hi)) return 0;
  let current = root;
  for (let i = 0; i < maxRefinements; i++) {
    const range = evaluateInterval(q, { lo: current.lo, hi: current.hi });
    if (range.lo.sign() > 0) return 1;
    if (range.hi.sign() < 0) return -1;
    current = refineRoot(current);
  }
  return null;
}

/** Compare two real algebraic roots exactly; null means resource limit/invalid input. */
export function compareAlgebraicRoots(a, b, maxRefinements = 256) {
  try {
    if (!validateRoot(a) || !validateRoot(b) || a.variable !== b.variable) return null;
    const pa = coefficients(a.polynomial, a.variable);
    const pb = coefficients(b.polynomial, b.variable);
    const common = gcdPoly(pa, pb);
    if (common.length > 1) {
      const lo = a.lo.cmp(b.lo) > 0 ? a.lo : b.lo;
      const hi = a.hi.cmp(b.hi) < 0 ? a.hi : b.hi;
      if (lo.cmp(hi) < 0 && hasRootInClosedInterval(common, lo, hi)) return 0;
    }
    let x = a, y = b;
    for (let i = 0; i < maxRefinements; i++) {
      if (x.hi.cmp(y.lo) <= 0) return -1;
      if (y.hi.cmp(x.lo) <= 0) return 1;
      if (x.hi.sub(x.lo).cmp(y.hi.sub(y.lo)) >= 0) x = refineRoot(x);
      else y = refineRoot(y);
    }
    return null;
  } catch { return null; }
}


import { resultantIn } from "./cad.js";

function polynomialFromCoefficients(values, variable) {
  let out = new Poly();
  const x = Poly.var(variable);
  values.forEach((c, i) => {
    if (!c.isZero()) out = out.add(x.pow(i).scale(c));
  });
  return out;
}
function overlaps(interval, root) {
  return root.hi.cmp(interval.lo) >= 0 && root.lo.cmp(interval.hi) <= 0;
}
function selectResultRoot(polynomial, intervalFactory, variable, refiners, maxRefinements = 128) {
  if (polynomial.isZero() || polynomial.isConst())
    throw new MathError("대수적 연산의 결과 다항식을 만들지 못했어요.");
  const decomposition = univariateSignCells(polynomial, variable);
  for (let i = 0; i <= maxRefinements; i++) {
    const interval = intervalFactory();
    const candidates = decomposition.roots.filter((r) => overlaps(interval, r));
    if (candidates.length === 1)
      return algebraicRoot(polynomial, variable, candidates[0].lo, candidates[0].hi);
    if (i === maxRefinements) break;
    for (let j = 0; j < refiners.length; j++) refiners[j] = refineRoot(refiners[j]);
  }
  throw new MathError("연산 결과의 대수적 근을 유일하게 식별하지 못했어요.");
}

/** Exact sum of two real algebraic numbers, represented by a resultant root. */
export function addAlgebraicRoots(a, b, options = {}) {
  if (!validateRoot(a) || !validateRoot(b)) throw new MathError("올바른 대수적 근이 필요해요.");
  const uName = "__alg_u", zName = "__alg_z";
  const u = Poly.var(uName), z = Poly.var(zName);
  const pa = polynomialFromCoefficients(coefficients(a.polynomial, a.variable), uName);
  const bc = coefficients(b.polynomial, b.variable);
  let transformed = new Poly();
  bc.forEach((c, i) => {
    if (!c.isZero()) transformed = transformed.add(z.sub(u).pow(i).scale(c));
  });
  const result = resultantIn(pa, transformed, uName, options);
  const refiners = [a, b];
  const enclosure = () => ({ lo: refiners[0].lo.add(refiners[1].lo), hi: refiners[0].hi.add(refiners[1].hi) });
  return selectResultRoot(result, enclosure, zName, refiners, options.maxRefinements ?? 128);
}

/** Exact product of two real algebraic numbers, represented by a resultant root. */
export function multiplyAlgebraicRoots(a, b, options = {}) {
  if (!validateRoot(a) || !validateRoot(b)) throw new MathError("올바른 대수적 근이 필요해요.");
  const uName = "__alg_u", zName = "__alg_z";
  const u = Poly.var(uName), z = Poly.var(zName);
  const pa = polynomialFromCoefficients(coefficients(a.polynomial, a.variable), uName);
  const bc = coefficients(b.polynomial, b.variable);
  const degree = bc.length - 1;
  let transformed = new Poly();
  bc.forEach((c, i) => {
    if (!c.isZero()) transformed = transformed.add(z.pow(i).mul(u.pow(degree - i)).scale(c));
  });
  const result = resultantIn(pa, transformed, uName, options);
  const refiners = [a, b];
  const enclosure = () => intervalMul(
    { lo: refiners[0].lo, hi: refiners[0].hi },
    { lo: refiners[1].lo, hi: refiners[1].hi },
  );
  return selectResultRoot(result, enclosure, zName, refiners, options.maxRefinements ?? 128);
}

/** Exact reciprocal of a nonzero real algebraic number. */
export function inverseAlgebraicRoot(root, options = {}) {
  if (!validateRoot(root)) throw new MathError("올바른 대수적 근이 필요해요.");
  const sign = signAtAlgebraicRoot(root, Poly.var(root.variable));
  if (sign === 0) throw new MathError("0인 대수적 수의 역수는 정의되지 않아요.");
  if (sign === null) throw new MathError("대수적 수의 부호를 판정하지 못했어요.");
  let current = root;
  for (let i = 0; i < (options.maxRefinements ?? 128) &&
      (current.lo.sign() === 0 || current.hi.sign() === 0 ||
       current.lo.sign() !== current.hi.sign()); i++) current = refineRoot(current);
  if (current.lo.sign() === 0 || current.hi.sign() === 0 ||
      current.lo.sign() !== current.hi.sign())
    throw new MathError("역수 계산을 위한 근 구간을 0에서 분리하지 못했어요.");
  const zName = "__alg_z";
  const u = Poly.var("__alg_u"), z = Poly.var(zName);
  const p = polynomialFromCoefficients(coefficients(root.polynomial, root.variable), "__alg_u");
  const relation = z.mul(u).sub(Poly.const(1));
  const result = resultantIn(p, relation, "__alg_u", options);
  const refiners = [current];
  const interval = () => ({
    lo: new Q(1n).div(refiners[0].hi),
    hi: new Q(1n).div(refiners[0].lo),
  });
  return selectResultRoot(result, interval, zName, refiners, options.maxRefinements ?? 128);
}

export function verifyAlgebraicOperation(type, a, b, result, options = {}) {
  try {
    const expected = type === "add" ? addAlgebraicRoots(a, b, options)
      : type === "multiply" ? multiplyAlgebraicRoots(a, b, options)
      : type === "inverse" ? inverseAlgebraicRoot(a, options) : null;
    return !!expected && compareAlgebraicRoots(expected, result) === 0;
  } catch { return false; }
}


/** Sort distinct algebraic roots and refine their intervals until they are disjoint. */
export function orderAlgebraicRoots(roots, maxRefinements = 256) {
  const sorted = [];
  for (const root of roots) {
    if (!validateRoot(root)) throw new MathError("올바른 대수적 근이 필요해요.");
    let inserted = false;
    for (let i = 0; i < sorted.length; i++) {
      const cmp = compareAlgebraicRoots(root, sorted[i], maxRefinements);
      if (cmp === null) throw new MathError("대수적 근의 순서를 판정하지 못했어요.");
      if (cmp === 0) { inserted = true; break; }
      if (cmp < 0) { sorted.splice(i, 0, root); inserted = true; break; }
    }
    if (!inserted) sorted.push(root);
  }
  for (let i = 0; i + 1 < sorted.length; i++) {
    let left = sorted[i], right = sorted[i + 1];
    let separated = false;
    for (let j = 0; j < maxRefinements; j++) {
      if (left.hi.cmp(right.lo) < 0) { separated = true; break; }
      left = refineRoot(left);
      right = refineRoot(right);
    }
    if (!separated && left.hi.cmp(right.lo) < 0) separated = true;
    if (!separated) throw new MathError("서로 다른 대수적 근의 구간을 분리하지 못했어요.");
    sorted[i] = left;
    sorted[i + 1] = right;
  }
  return sorted;
}


/** One exact Sturm-guided refinement step, exported for certified CAD lifting. */
export function refineAlgebraicRoot(root) {
  if (!validateRoot(root)) throw new MathError("올바른 대수적 근이 필요해요.");
  return refineRoot(root);
}
