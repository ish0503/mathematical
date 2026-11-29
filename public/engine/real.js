// Exact univariate real-root isolation and sign cells using Sturm sequences.
// This is the univariate foundation for CAD; it is not a multivariate CAD solver.
import { Q, MathError } from "./rational.js";

const trim = (a) => {
  while (a.length && a[a.length - 1].isZero()) a.pop();
  return a;
};
const zeroPoly = () => [];
const add = (a, b) => trim(Array.from({ length: Math.max(a.length, b.length) }, (_, i) =>
  (a[i] || Q.ZERO).add(b[i] || Q.ZERO)));
const neg = (a) => a.map((x) => x.neg());
const sub = (a, b) => add(a, neg(b));
const mul = (a, b) => {
  if (!a.length || !b.length) return zeroPoly();
  const out = Array.from({ length: a.length + b.length - 1 }, () => Q.ZERO);
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++)
    out[i + j] = out[i + j].add(a[i].mul(b[j]));
  return trim(out);
};
const scale = (a, c) => trim(a.map((x) => x.mul(c)));
const derivative = (a) => trim(a.slice(1).map((x, i) => x.mul(new Q(BigInt(i + 1)))));
const evaluate = (a, x) => {
  let out = Q.ZERO;
  for (let i = a.length - 1; i >= 0; i--) out = out.mul(x).add(a[i]);
  return out;
};
function divRem(a, b) {
  if (!b.length) throw new MathError("0 다항식으로 나눌 수 없어요.");
  let r = a.slice();
  const q = Array.from({ length: Math.max(0, a.length - b.length + 1) }, () => Q.ZERO);
  while (r.length >= b.length && r.length) {
    const shift = r.length - b.length;
    const c = r[r.length - 1].div(b[b.length - 1]);
    q[shift] = c;
    for (let i = 0; i < b.length; i++) r[i + shift] = r[i + shift].sub(c.mul(b[i]));
    trim(r);
  }
  return { quotient: trim(q), remainder: r };
}
function sturmFromCoefficients(coefficients) {
  const p = trim(coefficients.slice());
  if (!p.length) return [p];
  const dp = derivative(p);
  if (!dp.length) return [p];
  const seq = [p, dp];
  while (seq[seq.length - 1].length) {
    const r = divRem(seq[seq.length - 2], seq[seq.length - 1]).remainder;
    if (!r.length) break;
    seq.push(neg(r));
    if (seq.length > p.length + 1) throw new MathError("Sturm 수열 계산이 비정상적으로 길어요.");
  }
  return seq;
}
const variations = (signs) => {
  const s = signs.filter((x) => x !== 0);
  let count = 0;
  for (let i = 1; i < s.length; i++) if (s[i] !== s[i - 1]) count++;
  return count;
};
const variationAt = (seq, x) => variations(seq.map((p) => evaluate(p, x).sign()));
const variationInfinity = (seq, positive) => variations(seq.map((p) => {
  if (!p.length) return 0;
  const s = p[p.length - 1].sign();
  return positive || (p.length - 1) % 2 === 0 ? s : -s;
}));
const absQ = (q) => q.sign() < 0 ? q.neg() : q;
const ceilQ = (q) => (q.n + q.d - 1n) / q.d;

function rootBound(p) {
  const lead = absQ(p[p.length - 1]);
  let max = Q.ZERO;
  for (let i = 0; i < p.length - 1; i++) {
    const ratio = absQ(p[i]).div(lead);
    if (ratio.cmp(max) > 0) max = ratio;
  }
  return ceilQ(max) + 1n;
}
function countOpen(seq, p, lo, hi) {
  if (evaluate(p, lo).isZero() || evaluate(p, hi).isZero())
    throw new MathError("근 격리 구간의 끝점은 근이 아니어야 해요.");
  return variationAt(seq, lo) - variationAt(seq, hi);
}
function chooseSplit(p, lo, hi) {
  // A degree-d polynomial has at most d rational roots, so d+1 distinct
  // interior candidates guarantee a non-root split point.
  const degree = p.length - 1;
  for (let den = 2; den <= degree + 3; den++) {
    for (let num = 1; num < den; num++) {
      const x = lo.add(hi.sub(lo).mul(new Q(BigInt(num), BigInt(den))));
      if (!evaluate(p, x).isZero()) return x;
    }
  }
  throw new MathError("근 격리를 위한 유리수 분할점을 찾지 못했어요.");
}

/** Build a Sturm sequence for a univariate polynomial with rational coefficients. */
export function sturmSequence(poly, variable) {
  const vars = [...poly.vars(true)];
  if (vars.some((v) => v !== variable))
    throw new MathError("Sturm 판정은 현재 한 변수 다항식만 지원해요.");
  const coefficients = poly.coeffsIn(variable).map((p) => p.constValue());
  return sturmFromCoefficients(coefficients);
}

/** Count distinct real roots on the whole real line exactly. */
export function countRealRoots(poly, variable) {
  const seq = sturmSequence(poly, variable);
  if (!seq[0].length) return Infinity;
  return variationInfinity(seq, false) - variationInfinity(seq, true);
}

/**
 * Exact univariate sign-invariant decomposition.
 * Each returned root interval contains exactly one distinct real root;
 * each open cell between intervals has a rational sample with constant sign.
 */
export function univariateSignCells(poly, variable, maxDepth = 100) {
  const seq = sturmSequence(poly, variable);
  const p = seq[0];
  if (!p.length) return { variable, roots: [], cells: [{ left: null, right: null, sample: Q.ZERO, sign: 0 }], zero: true };
  if (p.length === 1) return { variable, roots: [], cells: [{ left: null, right: null, sample: Q.ZERO, sign: p[0].sign() }], zero: false };
  const bound = rootBound(p);
  const lo = new Q(-bound);
  const hi = new Q(bound);
  const roots = [];
  const isolate = (a, b, count, depth) => {
    if (!count) return;
    if (count === 1) {
      roots.push({ lo: a, hi: b });
      return;
    }
    if (depth >= maxDepth) throw new MathError("실근을 충분히 좁은 서로소 구간으로 격리하지 못했어요.");
    const mid = chooseSplit(p, a, b);
    const leftCount = countOpen(seq, p, a, mid);
    const rightCount = countOpen(seq, p, mid, b);
    if (leftCount + rightCount !== count) throw new MathError("Sturm 근 개수 검증에 실패했어요.");
    isolate(a, mid, leftCount, depth + 1);
    isolate(mid, b, rightCount, depth + 1);
  };
  const total = countOpen(seq, p, lo, hi);
  isolate(lo, hi, total, 0);
  roots.sort((a, b) => a.lo.cmp(b.lo));
  const cells = [];
  const firstSample = lo.sub(Q.ONE);
  cells.push({ left: null, right: roots[0]?.lo || null, sample: firstSample, sign: evaluate(p, firstSample).sign() });
  for (let i = 0; i + 1 < roots.length; i++) {
    const sample = roots[i].hi.add(roots[i + 1].lo).div(new Q(2n));
    cells.push({ left: roots[i].hi, right: roots[i + 1].lo, sample, sign: evaluate(p, sample).sign() });
  }
  const lastSample = hi.add(Q.ONE);
  if (roots.length) cells.push({ left: roots[roots.length - 1].hi, right: null, sample: lastSample, sign: evaluate(p, lastSample).sign() });
  if (!roots.length) cells[0] = { left: null, right: null, sample: Q.ZERO, sign: evaluate(p, Q.ZERO).sign() };
  return { variable, roots, cells, zero: false, sturm: seq };
}


/**
 * Independently verify a Sturm sign-decomposition certificate.
 * The verifier recomputes the Sturm sequence and root count; it never trusts
 * the sequence or the claimed signs supplied by the search procedure.
 */
export function verifySturmCertificate(poly, variable, decomposition) {
  try {
    const seq = sturmSequence(poly, variable);
    const p = seq[0];
    if (!decomposition || decomposition.variable !== variable ||
        !Array.isArray(decomposition.roots) || !Array.isArray(decomposition.cells)) return false;

    if (!p.length) {
      return decomposition.zero === true && decomposition.roots.length === 0 &&
        decomposition.cells.length === 1 && decomposition.cells[0].sign === 0;
    }
    if (p.length === 1) {
      return decomposition.zero === false && decomposition.roots.length === 0 &&
        decomposition.cells.length === 1 &&
        decomposition.cells[0].sign === p[0].sign() &&
        evaluate(p, decomposition.cells[0].sample).sign() === p[0].sign();
    }

    const expectedRoots = countRealRoots(poly, variable);
    if (decomposition.zero !== false || decomposition.roots.length !== expectedRoots ||
        decomposition.cells.length !== expectedRoots + 1) return false;

    let previousHi = null;
    for (const interval of decomposition.roots) {
      if (!interval || !interval.lo || !interval.hi ||
          interval.lo.cmp(interval.hi) >= 0 ||
          evaluate(p, interval.lo).isZero() || evaluate(p, interval.hi).isZero()) return false;
      if (previousHi && previousHi.cmp(interval.lo) >= 0) return false;
      if (countOpen(seq, p, interval.lo, interval.hi) !== 1) return false;
      previousHi = interval.hi;
    }

    for (let i = 0; i < decomposition.cells.length; i++) {
      const cell = decomposition.cells[i];
      if (!cell || !cell.sample || ![-1, 0, 1].includes(cell.sign)) return false;
      if (evaluate(p, cell.sample).isZero() || evaluate(p, cell.sample).sign() !== cell.sign) return false;
      if (i === 0 && decomposition.roots.length && cell.sample.cmp(decomposition.roots[0].lo) >= 0) return false;
      if (i > 0 && i < decomposition.roots.length &&
          (cell.sample.cmp(decomposition.roots[i - 1].hi) <= 0 ||
           cell.sample.cmp(decomposition.roots[i].lo) >= 0)) return false;
      if (i === decomposition.roots.length && decomposition.roots.length &&
          cell.sample.cmp(decomposition.roots[i - 1].hi) <= 0) return false;
    }
    return true;
  } catch {
    return false;
  }
}
