// Exact vertical CAD stacks over one algebraic base point for arbitrary y-degree.
import { Poly } from "./poly.js";
import { Q, MathError } from "./rational.js";
import { signAtAlgebraicRoot, compareAlgebraicRoots, verifyAlgebraicRoot } from "./algebraic.js";
import {
  AlgebraicField, isolateAlgebraicFiberRoots, orderAlgebraicFiberRoots,
  compareAlgebraicFiberRoots, signAtAlgebraicFiberRoot,
} from "./algebraic-field.js";

function sameQ(a, b) {
  return a instanceof Q && b instanceof Q && a.cmp(b) === 0;
}
function sectorSample(roots, i) {
  if (!roots.length) return Q.ZERO;
  if (i === 0) return roots[0].lo.sub(Q.ONE);
  if (i === roots.length) return roots[i - 1].hi.add(Q.ONE);
  return roots[i - 1].hi.add(roots[i].lo).div(new Q(2n));
}

/** Lift arbitrary rational-coefficient polynomials over a single real algebraic base point. */
export function cadLiftAlgebraicFiber(polynomials, baseRoot, baseVariable, liftVariable, options = {}) {
  if (!Array.isArray(polynomials) || !polynomials.length ||
      !verifyAlgebraicRoot(baseRoot) || baseRoot.variable !== baseVariable ||
      typeof liftVariable !== "string" || !liftVariable || liftVariable === baseVariable)
    throw new MathError("대수적 기저점과 리프트 변수 및 다항식 목록이 필요해요.");
  const decompositions = polynomials.map((p) => {
    if (!(p instanceof Poly) ||
        [...p.vars(true)].some((v) => v !== baseVariable && v !== liftVariable))
      throw new MathError("대수적 섬유 입력에는 기저 변수와 리프트 변수만 사용할 수 있어요.");
    return isolateAlgebraicFiberRoots(p, baseRoot, baseVariable, liftVariable, options);
  });
  const allRoots = decompositions.flatMap((d) => d.roots);
  const roots = orderAlgebraicFiberRoots(allRoots, options.maxRefinements ?? 256);
  const cells = [];
  for (let i = 0; i <= roots.length; i++) {
    const sample = sectorSample(roots, i);
    const sectorSigns = polynomials.map((p) =>
      signAtAlgebraicRoot(baseRoot, p.subst(liftVariable, Poly.const(sample)))
    );
    if (sectorSigns.some((s) => s === null))
      throw new MathError("대수적 기저점의 섹터 부호를 판정하지 못했어요.");
    cells.push({
      kind: "sector", leftRoot: i === 0 ? null : i - 1,
      rightRoot: i === roots.length ? null : i, sample, signs: sectorSigns,
    });
    if (i < roots.length) {
      const signs = polynomials.map((p) =>
        signAtAlgebraicFiberRoot(roots[i], p, options.maxRefinements ?? 256)
      );
      if (signs.some((s) => s === null))
        throw new MathError("대수적 단면의 부호를 판정하지 못했어요.");
      cells.push({ kind: "section", rootIndex: i, signs });
    }
  }
  return {
    baseRoot, baseVariable, liftVariable, input: polynomials.slice(),
    decompositions, roots, cells,
  };
}

/** Verify the complete lifted fiber, including root representations and all sign vectors. */
export function verifyCadAlgebraicFiberCertificate(cert) {
  try {
    if (!cert || cert.type !== "cad-algebraic-fiber") return false;
    const expected = cadLiftAlgebraicFiber(
      cert.input, cert.baseRoot, cert.baseVariable, cert.liftVariable, cert.options || {},
    );
    if (compareAlgebraicRoots(expected.baseRoot, cert.baseRoot) !== 0 ||
        expected.roots.length !== cert.roots?.length ||
        expected.cells.length !== cert.cells?.length ||
        expected.decompositions.length !== cert.decompositions?.length) return false;
    const F = new AlgebraicField(cert.baseRoot);
    for (let i = 0; i < expected.decompositions.length; i++) {
      const a = expected.decompositions[i], b = cert.decompositions[i];
      if (a.zero !== b?.zero || a.roots.length !== b?.roots?.length) return false;
    }
    for (let i = 0; i < expected.roots.length; i++) {
      const a = expected.roots[i], b = cert.roots[i];
      if (compareAlgebraicFiberRoots(a, b) !== 0 ||
          !sameQ(a.lo, b.lo) || !sameQ(a.hi, b.hi) ||
          a.coefficients.length !== b.coefficients?.length ||
          a.coefficients.some((c, j) => F.sign(F.sub(c, b.coefficients[j])) !== 0)) return false;
    }
    for (let i = 0; i < expected.cells.length; i++) {
      const a = expected.cells[i], b = cert.cells[i];
      if (!b || a.kind !== b.kind || a.leftRoot !== b.leftRoot ||
          a.rightRoot !== b.rightRoot || a.rootIndex !== b.rootIndex ||
          (a.kind === "sector" ? !sameQ(a.sample, b.sample) : b.sample !== undefined) ||
          !Array.isArray(b.signs) || a.signs.length !== b.signs.length ||
          a.signs.some((s, j) => s !== b.signs[j])) return false;
    }
    return true;
  } catch { return false; }
}
