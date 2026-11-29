// Exact lifting of a multivariate polynomial family over one rational base point.
// This constructs a certified vertical fiber, not a complete CAD of the base space.
import { Poly, isAtom } from "./poly.js";
import { Q, MathError } from "./rational.js";
import { univariateSignCells } from "./real.js";
import { algebraicRoots, orderAlgebraicRoots, signAtAlgebraicRoot, compareAlgebraicRoots } from "./algebraic.js";

function sameQ(a, b) {
  return a instanceof Q && b instanceof Q && a.cmp(b) === 0;
}
function samePolynomials(a, b) {
  return Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
    a.every((p, i) => p instanceof Poly && b[i] instanceof Poly && p.equals(b[i]));
}
function signsAtRational(polynomials, variable, sample) {
  return polynomials.map((p) => p.subst(variable, Poly.const(sample)).constValue().sign());
}

/**
 * Lift a single rational base point into an exact one-dimensional sign-invariant fiber.
 * baseAssignments: [{ variable: "x", value: Q }]
 */
export function cadLiftRationalFiber(polynomials, baseAssignments, liftVariable, options = {}) {
  if (!Array.isArray(polynomials) || !polynomials.length ||
      !Array.isArray(baseAssignments) || typeof liftVariable !== "string" || !liftVariable || isAtom(liftVariable))
    throw new MathError("CAD fiber에는 다항식, 유리수 기저점, 리프트 변수가 필요해요.");
  const assigned = new Set();
  const normalizedAssignments = baseAssignments.map(({ variable, value }) => {
    if (typeof variable !== "string" || !variable || variable === liftVariable || isAtom(variable) || assigned.has(variable))
      throw new MathError("CAD 기저 변수 대입이 올바르지 않아요.");
    assigned.add(variable);
    return { variable, value: Q.of(value) };
  });
  const specialized = polynomials.map((p) => {
    if (!(p instanceof Poly)) throw new MathError("CAD 입력은 다항식이어야 해요.");
    let q = p;
    for (const { variable, value } of normalizedAssignments)
      q = q.subst(variable, Poly.const(value));
    for (const v of q.vars(true))
      if (v !== liftVariable || isAtom(v))
        throw new MathError("기저점 대입 후에는 리프트 변수만 남아야 해요.");
    return q;
  });

  const allRoots = [];
  for (const p of specialized) {
    const decomposition = univariateSignCells(p, liftVariable);
    allRoots.push(...algebraicRoots(p, liftVariable, decomposition));
  }
  const roots = orderAlgebraicRoots(allRoots, options.maxRefinements ?? 256);
  const cells = [];
  for (let i = 0; i <= roots.length; i++) {
    let sample;
    if (!roots.length) sample = Q.ZERO;
    else if (i === 0) sample = roots[0].lo.sub(Q.ONE);
    else if (i === roots.length) sample = roots[i - 1].hi.add(Q.ONE);
    else sample = roots[i - 1].hi.add(roots[i].lo).div(new Q(2n));
    cells.push({
      kind: "sector",
      leftRoot: i === 0 ? null : i - 1,
      rightRoot: i === roots.length ? null : i,
      sample,
      signs: signsAtRational(specialized, liftVariable, sample),
    });
    if (i < roots.length) {
      const signs = specialized.map((p) => signAtAlgebraicRoot(roots[i], p, options.maxRefinements ?? 256));
      if (signs.some((s) => s === null))
        throw new MathError("대수적 단면에서 다항식의 부호를 판정하지 못했어요.");
      cells.push({ kind: "section", rootIndex: i, signs });
    }
  }
  return {
    liftVariable,
    baseAssignments: normalizedAssignments,
    input: polynomials.slice(),
    specialized,
    roots,
    cells,
  };
}

/** Recompute a rational fiber and compare every claimed root, sample, and sign. */
export function verifyCadRationalFiberCertificate(cert) {
  try {
    if (!cert || cert.type !== "cad-rational-fiber") return false;
    const expected = cadLiftRationalFiber(
      cert.input, cert.baseAssignments, cert.liftVariable, cert.options || {},
    );
    if (!samePolynomials(expected.specialized, cert.specialized) ||
        expected.roots.length !== cert.roots?.length ||
        expected.cells.length !== cert.cells?.length) return false;
    for (let i = 0; i < expected.roots.length; i++)
      if (compareAlgebraicRoots(expected.roots[i], cert.roots[i]) !== 0) return false;
    for (let i = 0; i < expected.cells.length; i++) {
      const a = expected.cells[i], b = cert.cells[i];
      const sampleMatches = a.kind === "sector" ? sameQ(a.sample, b?.sample) : b?.sample === undefined;
      if (!b || a.kind !== b.kind || a.leftRoot !== b.leftRoot ||
          a.rightRoot !== b.rightRoot || a.rootIndex !== b.rootIndex ||
          !sampleMatches ||
          !Array.isArray(b.signs) || a.signs.length !== b.signs.length ||
          a.signs.some((s, j) => s !== b.signs[j])) return false;
    }
    return true;
  } catch { return false; }
}
