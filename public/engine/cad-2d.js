// Complete sign-invariant 2D CAD for rational polynomials, using exact algebraic fibers.
import { Poly, isAtom } from "./poly.js";
import { Q, MathError } from "./rational.js";
import { projectOne } from "./cad.js";
import { univariateSignCells } from "./real.js";
import { algebraicRoots, orderAlgebraicRoots, compareAlgebraicRoots, signAtAlgebraicRoot } from "./algebraic.js";
import { cadLiftAlgebraicFiber } from "./cad-algebraic-fiber.js";
import { compareAlgebraicFiberRoots } from "./algebraic-field.js";

function sameQ(a, b) {
  return a instanceof Q && b instanceof Q && a.cmp(b) === 0;
}
function sectorSample(roots, i) {
  if (!roots.length) return Q.ZERO;
  if (i === 0) return roots[0].lo.sub(Q.ONE);
  if (i === roots.length) return roots[i - 1].hi.add(Q.ONE);
  return roots[i - 1].hi.add(roots[i].lo).div(new Q(2n));
}
function isRationalBivariate(p, x, y) {
  return p instanceof Poly &&
    [...p.vars(true)].every((v) => (v === x || v === y) && !isAtom(v));
}
function uniquePolynomials(polynomials) {
  const out = [];
  for (const p of polynomials) {
    if (!(p instanceof Poly) || p.isZero() || p.isConst()) continue;
    if (!out.some((q) => q.equals(p) || q.equals(p.neg()))) out.push(p);
  }
  return out;
}
function rationalFiber(polynomials, xVariable, yVariable, xSample, options) {
  const specialized = polynomials.map((p) => p.subst(xVariable, Poly.const(xSample)));
  const roots = [];
  const decompositions = specialized.map((p) => {
    const d = univariateSignCells(p, yVariable, options.maxDepth ?? 100);
    if (!d.zero) roots.push(...algebraicRoots(p, yVariable, d));
    return d;
  });
  const ordered = orderAlgebraicRoots(roots, options.maxRefinements ?? 256);
  const cells = [];
  for (let i = 0; i <= ordered.length; i++) {
    const sample = sectorSample(ordered, i);
    cells.push({
      kind: "sector", leftRoot: i === 0 ? null : i - 1,
      rightRoot: i === ordered.length ? null : i,
      sample,
      signs: specialized.map((p) => {
        const v = p.subst(yVariable, Poly.const(sample));
        return v.isZero() ? 0 : v.constValue().sign();
      }),
    });
    if (i < ordered.length) {
      const signs = specialized.map((p) => signAtAlgebraicRoot(ordered[i], p, options.maxRefinements ?? 256));
      if (signs.some((s) => s === null)) throw new MathError("유리수 기저 섹터의 대수적 단면 부호를 판정하지 못했어요.");
      cells.push({ kind: "section", rootIndex: i, signs });
    }
  }
  return { xSample, specialized, decompositions, roots: ordered, cells };
}
function sameFiber(a, b) {
  if (!b || a.roots.length !== b.roots?.length || a.cells.length !== b.cells?.length ||
      a.decompositions.length !== b.decompositions?.length) return false;
  for (let i = 0; i < a.roots.length; i++) {
    const cmp = a.baseRoot
      ? compareAlgebraicFiberRoots(a.roots[i], b.roots[i])
      : compareAlgebraicRoots(a.roots[i], b.roots[i]);
    if (cmp !== 0 || !sameQ(a.roots[i].lo, b.roots[i].lo) ||
        !sameQ(a.roots[i].hi, b.roots[i].hi)) return false;
  }
  for (let i = 0; i < a.decompositions.length; i++) {
    const x = a.decompositions[i], y = b.decompositions[i];
    if (x.zero !== y?.zero || x.roots.length !== y?.roots?.length) return false;
  }
  return sameCells(a.cells, b.cells);
}
function sameCells(a, b) {
  return Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
    a.every((x, i) => x.kind === b[i]?.kind &&
      x.leftRoot === b[i].leftRoot && x.rightRoot === b[i].rightRoot &&
      x.rootIndex === b[i].rootIndex &&
      (x.kind === "sector" ? sameQ(x.sample, b[i].sample) : b[i].sample === undefined) &&
      Array.isArray(b[i].signs) && x.signs.length === b[i].signs.length &&
      x.signs.every((s, j) => s === b[i].signs[j]));
}

/**
 * Build a full sign-invariant decomposition of R^2 for rational polynomials.
 * Projection coefficients/discriminants/resultants partition the x-axis;
 * every rational sector and algebraic section is lifted exactly in y.
 */
export function cadDecompose2D(polynomials, baseVariable, liftVariable, options = {}) {
  if (!Array.isArray(polynomials) || !polynomials.length ||
      typeof baseVariable !== "string" || typeof liftVariable !== "string" ||
      !baseVariable || !liftVariable || baseVariable === liftVariable ||
      isAtom(baseVariable) || isAtom(liftVariable) ||
      polynomials.some((p) => !isRationalBivariate(p, baseVariable, liftVariable)))
    throw new MathError("2차원 CAD에는 두 일반 변수의 유리수 다항식 목록이 필요해요.");
  // A 2D CAD needs one projection step (eliminate y); the remaining x-axis
  // is decomposed directly by exact univariate Sturm isolation.
  const projected = projectOne(polynomials, liftVariable, options);
  const projection = {
    variableOrder: [baseVariable, liftVariable],
    levels: [{ eliminated: liftVariable, polynomials: projected }],
    base: projected,
  };
  const basePolynomials = uniquePolynomials(projected);
  const baseRoots = [];
  const baseDecompositions = basePolynomials.map((p) => {
    const d = univariateSignCells(p, baseVariable, options.maxDepth ?? 100);
    if (!d.zero) baseRoots.push(...algebraicRoots(p, baseVariable, d));
    return d;
  });
  const roots = orderAlgebraicRoots(baseRoots, options.maxRefinements ?? 256);
  const baseCells = [];
  for (let i = 0; i <= roots.length; i++) {
    const xSample = sectorSample(roots, i);
    const fiber = rationalFiber(polynomials, baseVariable, liftVariable, xSample, options);
    baseCells.push({
      kind: "sector", leftRoot: i === 0 ? null : i - 1,
      rightRoot: i === roots.length ? null : i,
      sample: xSample, fiber,
    });
    if (i < roots.length) {
      const algebraicFiber = cadLiftAlgebraicFiber(
        polynomials, roots[i], baseVariable, liftVariable, options,
      );
      baseCells.push({ kind: "section", rootIndex: i, fiber: algebraicFiber });
    }
  }
  return {
    type: "cad-2d", baseVariable, liftVariable, input: polynomials.slice(),
    projection, basePolynomials, baseDecompositions, baseRoots: roots, baseCells, options,
  };
}

/** Rebuild every projection, base root, fiber root, and sign vector independently. */
export function verifyCad2DCertificate(cert) {
  try {
    if (!cert || cert.type !== "cad-2d") return false;
    const expected = cadDecompose2D(cert.input, cert.baseVariable, cert.liftVariable, cert.options || {});
    const sameSet = (a, b) => Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
      a.every((p) => p instanceof Poly && b.some((q) => q instanceof Poly && p.equals(q)));
    if (!sameSet(expected.projection.base, cert.projection?.base) ||
        expected.projection.levels.length !== cert.projection.levels?.length ||
        !expected.projection.levels.every((l, i) =>
          l.eliminated === cert.projection.levels[i].eliminated &&
          sameSet(l.polynomials, cert.projection.levels[i].polynomials)) ||
        !sameSet(expected.basePolynomials, cert.basePolynomials) ||
        expected.baseDecompositions.length !== cert.baseDecompositions?.length ||
        expected.baseRoots.length !== cert.baseRoots?.length ||
        expected.baseCells.length !== cert.baseCells?.length) return false;
    for (let i = 0; i < expected.baseRoots.length; i++) {
      if (compareAlgebraicRoots(expected.baseRoots[i], cert.baseRoots[i]) !== 0 ||
          !sameQ(expected.baseRoots[i].lo, cert.baseRoots[i].lo) ||
          !sameQ(expected.baseRoots[i].hi, cert.baseRoots[i].hi)) return false;
    }
    for (let i = 0; i < expected.baseDecompositions.length; i++) {
      const a = expected.baseDecompositions[i], b = cert.baseDecompositions[i];
      if (a.zero !== b?.zero || a.roots.length !== b?.roots?.length) return false;
    }
    for (let i = 0; i < expected.baseCells.length; i++) {
      const a = expected.baseCells[i], b = cert.baseCells[i];
      if (!b || a.kind !== b.kind || a.leftRoot !== b.leftRoot ||
          a.rightRoot !== b.rightRoot || a.rootIndex !== b.rootIndex) return false;
      if (a.kind === "sector") {
        if (!sameQ(a.sample, b.sample) || !sameFiber(a.fiber, b.fiber)) return false;
      } else if (!sameFiber(a.fiber, b.fiber)) return false;
    }
    return true;
  } catch { return false; }
}

/** Prove a polynomial sign condition by checking every sign-invariant 2D CAD cell. */
export function cadProve2DNonnegative(target, strict, H, options = {}) {
  const eqs = H?.eqs || [];
  const ineqs = H?.ineqs || [];
  const all = [...eqs, ...ineqs.map((h) => h.poly), target];
  const vars = [...new Set(all.flatMap((p) => [...p.vars(true)]))].filter((v) => !isAtom(v)).sort();
  if (vars.length !== 2 || all.some((p) => [...p.vars(true)].some(isAtom))) return null;

  // Try both projection orientations. A high degree in the lift variable can
  // exceed the Sylvester-matrix budget even when the opposite orientation fits.
  const orientations = [[vars[0], vars[1]], [vars[1], vars[0]]];
  for (const [baseVariable, liftVariable] of orientations) {
    try {
      const arrangement = cadDecompose2D(all, baseVariable, liftVariable, options);
      for (let bi = 0; bi < arrangement.baseCells.length; bi++) {
        const baseCell = arrangement.baseCells[bi];
        for (let fi = 0; fi < baseCell.fiber.cells.length; fi++) {
          const signs = baseCell.fiber.cells[fi].signs;
          if (signs.slice(0, eqs.length).some((s) => s !== 0)) continue;
          const assumptionSigns = signs.slice(eqs.length, eqs.length + ineqs.length);
          if (assumptionSigns.some((s, i) => ineqs[i].strict ? s <= 0 : s < 0)) continue;
          const targetSign = signs[signs.length - 1];
          if (strict ? targetSign <= 0 : targetSign < 0)
            return { proved: false, violatingCell: { baseIndex: bi, fiberIndex: fi, signs } };
        }
      }
      return {
        proved: true,
        certificate: {
          type: "cad-2d-nonnegative", target, strict,
          eqs: eqs.slice(),
          ineqs: ineqs.map((h) => ({ poly: h.poly, strict: !!h.strict })),
          arrangement,
        },
      };
    } catch {
      // Retry with the other variable as the lift variable.
    }
  }
  return null;
}

/** Kernel verifier reconstructs the CAD and rechecks the implication on all cells. */
export function verifyCad2DNonnegativeCertificate(cert) {
  try {
    if (!cert || cert.type !== "cad-2d-nonnegative" ||
        !(cert.target instanceof Poly) || typeof cert.strict !== "boolean" ||
        !Array.isArray(cert.eqs) || !Array.isArray(cert.ineqs) ||
        cert.ineqs.some((h) => !(h?.poly instanceof Poly) || typeof h.strict !== "boolean"))
      return false;
    const input = [...cert.eqs, ...cert.ineqs.map((h) => h.poly), cert.target];
    if (input.some((p) => !(p instanceof Poly)) ||
        input.length !== cert.arrangement?.input?.length ||
        !input.every((p, i) => p.equals(cert.arrangement.input[i])) ||
        !verifyCad2DCertificate(cert.arrangement)) return false;
    // The CAD verifier has independently reconstructed every cell and sign.
    // Reuse those verified signs here instead of constructing the expensive CAD again.
    for (const baseCell of cert.arrangement.baseCells) {
      for (const fiberCell of baseCell.fiber.cells) {
        const signs = fiberCell.signs;
        if (signs.slice(0, cert.eqs.length).some((s) => s !== 0)) continue;
        const assumptionSigns = signs.slice(cert.eqs.length, cert.eqs.length + cert.ineqs.length);
        if (assumptionSigns.some((s, i) => cert.ineqs[i].strict ? s <= 0 : s < 0)) continue;
        const targetSign = signs[signs.length - 1];
        if (cert.strict ? targetSign <= 0 : targetSign < 0) return false;
      }
    }
    return true;
  } catch { return false; }
}
