// Restricted exact CAD lifting over one real algebraic base point.
// Supported input polynomials have the monic-linear form y - g(x).
import { Poly, isAtom } from "./poly.js";
import { Q, MathError } from "./rational.js";
import { resultantIn } from "./cad.js";
import { univariateSignCells } from "./real.js";
import {
  verifyAlgebraicRoot, refineAlgebraicRoot, algebraicRoot,
  orderAlgebraicRoots, compareAlgebraicRoots,
} from "./algebraic.js";

function intervalAdd(a, b) {
  return { lo: a.lo.add(b.lo), hi: a.hi.add(b.hi) };
}
function intervalMul(a, b) {
  const v = [a.lo.mul(b.lo), a.lo.mul(b.hi), a.hi.mul(b.lo), a.hi.mul(b.hi)];
  return {
    lo: v.reduce((x, y) => x.cmp(y) <= 0 ? x : y),
    hi: v.reduce((x, y) => x.cmp(y) >= 0 ? x : y),
  };
}
function evaluateInterval(poly, variable, interval) {
  const cs = poly.coeffsIn(variable).map((c) => {
    if (!c.isConst()) throw new MathError("기저 다항식은 유리수 계수 단변수여야 해요.");
    return c.constValue();
  });
  let out = { lo: Q.ZERO, hi: Q.ZERO };
  for (let i = cs.length - 1; i >= 0; i--) {
    out = intervalMul(out, interval);
    out = intervalAdd(out, { lo: cs[i], hi: cs[i] });
  }
  return out;
}
function isUnivariateRational(poly, variable) {
  return poly instanceof Poly && [...poly.vars(true)].every((v) => v === variable && !isAtom(v)) &&
    poly.coeffsIn(variable).every((c) => c.isConst());
}
function sameQ(a, b) {
  return a instanceof Q && b instanceof Q && a.cmp(b) === 0;
}
function compareRationalToRoot(value, root, maxRefinements = 256) {
  let current = root;
  for (let i = 0; i < maxRefinements; i++) {
    if (value.cmp(current.lo) <= 0) return -1;
    if (value.cmp(current.hi) >= 0) return 1;
    current = refineAlgebraicRoot(current);
  }
  return null;
}
function sameRoots(a, b) {
  return Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
    a.every((r, i) => compareAlgebraicRoots(r, b[i]) === 0);
}

/**
 * Lift a single algebraic x-coordinate over polynomials y - g(x).
 * The resultant eliminates x; rational interval images select the correct y-root.
 */
export function cadLiftAlgebraicLinearFiber(polynomials, baseRoot, baseVariable, liftVariable, options = {}) {
  if (!verifyAlgebraicRoot(baseRoot) || baseRoot.variable !== baseVariable ||
      typeof liftVariable !== "string" || !liftVariable || liftVariable === baseVariable || isAtom(liftVariable) ||
      !Array.isArray(polynomials) || !polynomials.length)
    throw new MathError("유효한 대수적 기저점과 두 변수가 필요해요.");
  const graphs = polynomials.map((p) => {
    if (!(p instanceof Poly) || !p.equals(Poly.var(liftVariable).sub(
      Poly.var(liftVariable).sub(p)
    ))) {
      // The exact structural condition is checked below without relying on syntax.
    }
    if (!(p instanceof Poly) || p.degreeIn(liftVariable) !== 1 ||
        !p.coeffsIn(liftVariable)[1]?.isConst() ||
        !p.coeffsIn(liftVariable)[1].constValue().isOne() ||
        [...p.vars(true)].some((v) => v !== baseVariable && v !== liftVariable) ||
        !isUnivariateRational(p.coeffsIn(liftVariable)[0], baseVariable))
      throw new MathError("현재 대수적 기저점 리프팅은 y - g(x) 꼴의 다항식만 지원해요.");
    return p.coeffsIn(liftVariable)[0].neg();
  });

  const resultRoots = [];
  const maxRefinements = options.maxRefinements ?? 256;
  for (const graph of graphs) {
    const resultant = resultantIn(baseRoot.polynomial, Poly.var(liftVariable).sub(graph), baseVariable, options);
    const decomposition = univariateSignCells(resultant, liftVariable);
    let currentBase = baseRoot;
    let selected = null;
    for (let i = 0; i < maxRefinements; i++) {
      const image = evaluateInterval(graph, baseVariable, { lo: currentBase.lo, hi: currentBase.hi });
      const candidates = decomposition.roots.filter((r) =>
        r.hi.cmp(image.lo) >= 0 && r.lo.cmp(image.hi) <= 0
      );
      if (candidates.length === 1) {
        selected = algebraicRoot(resultant, liftVariable, candidates[0].lo, candidates[0].hi);
        break;
      }
      currentBase = refineAlgebraicRoot(currentBase);
    }
    if (!selected) throw new MathError("resultant 근 중 대수적 함수값을 유일하게 식별하지 못했어요.");
    resultRoots.push(selected);
  }

  const roots = orderAlgebraicRoots(resultRoots, maxRefinements);
  const cells = [];
  const signAtSection = (sectionRoot, graphRoot) => {
    const cmp = compareAlgebraicRoots(sectionRoot, graphRoot, maxRefinements);
    return cmp;
  };
  for (let i = 0; i <= roots.length; i++) {
    let sample;
    if (!roots.length) sample = Q.ZERO;
    else if (i === 0) sample = roots[0].lo.sub(Q.ONE);
    else if (i === roots.length) sample = roots[i - 1].hi.add(Q.ONE);
    else sample = roots[i - 1].hi.add(roots[i].lo).div(new Q(2n));
    const sectorSigns = roots.map((root) => {
      const cmp = compareRationalToRoot(sample, root, maxRefinements);
      return cmp === null ? null : cmp;
    });
    if (sectorSigns.some((s) => s === null)) throw new MathError("섹터 부호를 판정하지 못했어요.");
    cells.push({
      kind: "sector", leftRoot: i === 0 ? null : i - 1,
      rightRoot: i === roots.length ? null : i, sample,
      signs: sectorSigns,
    });
    if (i < roots.length) {
      const signs = roots.map((root) => signAtSection(roots[i], root));
      if (signs.some((s) => s === null)) throw new MathError("대수적 단면의 부호를 판정하지 못했어요.");
      cells.push({ kind: "section", rootIndex: i, signs });
    }
  }
  return {
    baseVariable, baseRoot, liftVariable, input: polynomials.slice(),
    graphs, roots, cells,
  };
}

export function verifyCadAlgebraicLinearFiberCertificate(cert) {
  try {
    if (!cert || cert.type !== "cad-algebraic-linear-fiber") return false;
    const expected = cadLiftAlgebraicLinearFiber(
      cert.input, cert.baseRoot, cert.baseVariable, cert.liftVariable, cert.options || {},
    );
    if (!expected.graphs.every((g, i) => g.equals(cert.graphs[i])) ||
        !sameRoots(expected.roots, cert.roots) || expected.cells.length !== cert.cells?.length) return false;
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
