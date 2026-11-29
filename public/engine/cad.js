// Exact Collins-style projection polynomials for a small rational-polynomial CAD base.
// This module deliberately implements projection only; algebraic lifting and a full CAD
// sign-invariance proof are separate stages and are not claimed here.
import { Poly, isAtom } from "./poly.js";
import { Q, MathError } from "./rational.js";

function trim(a) {
  while (a.length && a[a.length - 1].isZero()) a.pop();
  return a;
}

function determinant(matrix, maxSize) {
  const n = matrix.length;
  if (!n) return Poly.const(1);
  if (n > maxSize || matrix.some((row) => row.length !== n))
    throw new MathError("CAD resultant 행렬이 설정된 크기 제한을 넘었어요.");
  const visit = (row, used, inversions) => {
    if (row === n) return { even: Poly.const(1), odd: Poly.const(0) };
    let even = new Poly(), odd = new Poly();
    for (let col = 0; col < n; col++) {
      if (used & (1 << col) || matrix[row][col].isZero()) continue;
      const lower = visit(row + 1, used | (1 << col), inversions +
        Array.from({ length: n - col - 1 }, (_, i) => col + i + 1).filter((i) => (used & (1 << i)) !== 0).length);
      const termEven = matrix[row][col].mul(lower.even);
      const termOdd = matrix[row][col].mul(lower.odd);
      if (inversions % 2) {
        even = even.add(termOdd);
        odd = odd.add(termEven);
      } else {
        even = even.add(termEven);
        odd = odd.add(termOdd);
      }
    }
    return { even, odd };
  };
  const parts = visit(0, 0, 0);
  return parts.even.sub(parts.odd);
}

/** Resultant with respect to v, using an exact Sylvester determinant. */
export function resultantIn(a, b, v, options = {}) {
  const ac = trim(a.coeffsIn(v));
  const bc = trim(b.coeffsIn(v));
  if (!ac.length || !bc.length) return new Poly();
  const m = ac.length - 1, n = bc.length - 1;
  if (m === 0 && n === 0) return Poly.const(1);
  const size = m + n;
  if (size > (options.maxMatrixSize ?? 8))
    throw new MathError("CAD resultant 차수가 제한을 넘었어요.", "변수 차수를 낮추거나 maxMatrixSize를 높여 보세요.");
  if (m === 0) return ac[0].pow(n);
  if (n === 0) return bc[0].pow(m);
  const A = ac.slice().reverse(), B = bc.slice().reverse();
  const rows = [];
  for (let i = 0; i < n; i++) rows.push([...Array.from({length:i},()=>new Poly()), ...A, ...Array.from({length:n-i-1},()=>new Poly())].slice(0,size));
  for (let i = 0; i < m; i++) rows.push([...Array.from({length:i},()=>new Poly()), ...B, ...Array.from({length:m-i-1},()=>new Poly())].slice(0,size));
  return determinant(rows, options.maxMatrixSize ?? 8);
}

function addUnique(out, p) {
  if (!p || p.isZero() || p.isConst()) return;
  if (!out.some((q) => q.equals(p))) out.push(p);
}

/**
 * One projection step: coefficients, discriminants (Res(f, df/dv)),
 * and pairwise resultants. Output contains no occurrences of v.
 */
export function projectOne(polynomials, v, options = {}) {
  const out = [];
  const active = [];
  for (const p of polynomials) {
    if (!(p instanceof Poly)) throw new MathError("CAD 입력은 다항식이어야 해요.");
    if (p.vars(true).has(v)) {
      const cs = p.coeffsIn(v);
      for (const c of cs) addUnique(out, c);
      const degree = cs.length - 1;
      if (degree > 1) {
        addUnique(out, resultantIn(p, pDerivative(p, v), v, options));
      }
      active.push(p);
    } else addUnique(out, p);
  }
  for (let i = 0; i < active.length; i++)
    for (let j = i + 1; j < active.length; j++)
      addUnique(out, resultantIn(active[i], active[j], v, options));
  if (out.some((p) => p.vars(true).has(v)))
    throw new MathError("CAD projection이 제거 변수에 의존하는 결과를 만들었어요.");
  return out;
}

function pDerivative(p, v) {
  let out = new Poly();
  p.coeffsIn(v).slice(1).forEach((c, i) => {
    out = out.add(c.scale(new Q(BigInt(i + 1))).mul(Poly.var(v).pow(i)));
  });
  return out;
}

/**
 * Build a projection tower in the supplied variable order (base to top).
 * The final level contains only parameter polynomials. This is a projection
 * operator, not a complete CAD decomposition or a quantified formula solver.
 */
export function cadProjection(polynomials, variableOrder, options = {}) {
  if (!Array.isArray(polynomials) || !Array.isArray(variableOrder) || !variableOrder.length)
    throw new MathError("CAD에는 다항식 목록과 변수 순서가 필요해요.");
  if (new Set(variableOrder).size !== variableOrder.length ||
      variableOrder.some((v) => typeof v !== "string" || !v || isAtom(v)))
    throw new MathError("CAD 변수 순서는 서로 다른 일반 변수여야 해요.");
  for (const p of polynomials) {
    if (!(p instanceof Poly)) throw new MathError("CAD 입력은 다항식이어야 해요.");
    for (const v of p.vars(true)) if (isAtom(v) || !variableOrder.includes(v))
      throw new MathError("CAD는 지정된 일반 변수의 유리수 다항식만 지원해요.");
  }
  let current = polynomials.slice();
  const levels = [];
  for (const v of variableOrder.slice().reverse()) {
    current = projectOne(current, v, options);
    levels.push({ eliminated: v, polynomials: current });
  }
  return { variableOrder: variableOrder.slice(), levels, base: current };
}
