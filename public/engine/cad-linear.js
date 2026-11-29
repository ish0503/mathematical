// Exact 2D CAD for arrangements of monic-linear polynomial graphs y - g(x).
// Pairwise graph intersections partition the x-axis; every vertical stack is sign-invariant.
import { Poly, isAtom } from "./poly.js";
import { Q, MathError } from "./rational.js";
import { univariateSignCells } from "./real.js";
import { algebraicRoots, orderAlgebraicRoots, compareAlgebraicRoots } from "./algebraic.js";
import { cadLiftAlgebraicLinearFiber } from "./cad-algebraic.js";

function isUnivariateRational(poly, variable) {
  return poly instanceof Poly &&
    [...poly.vars(true)].every((v) => v === variable && !isAtom(v)) &&
    poly.coeffsIn(variable).every((c) => c.isConst());
}
function sameQ(a, b) {
  return a instanceof Q && b instanceof Q && a.cmp(b) === 0;
}
function signAtRationalSector(sample, value) {
  return sample.cmp(value);
}
function rationalFiber(graphValues) {
  const levels = [...new Set(graphValues.map((v) => v.toString()))]
    .map((s) => new Q(BigInt(s.includes("/") ? s.split("/")[0] : s),
      BigInt(s.includes("/") ? s.split("/")[1] : "1")))
    .sort((a, b) => a.cmp(b));
  const cells = [];
  for (let i = 0; i <= levels.length; i++) {
    let sample;
    if (!levels.length) sample = Q.ZERO;
    else if (i === 0) sample = levels[0].sub(Q.ONE);
    else if (i === levels.length) sample = levels[i - 1].add(Q.ONE);
    else sample = levels[i - 1].add(levels[i]).div(new Q(2n));
    cells.push({
      kind: "sector", leftRoot: i === 0 ? null : i - 1,
      rightRoot: i === levels.length ? null : i,
      sample, signs: graphValues.map((v) => signAtRationalSector(sample, v)),
    });
    if (i < levels.length) {
      cells.push({
        kind: "section", rootIndex: i,
        signs: graphValues.map((v) => levels[i].cmp(v)),
      });
    }
  }
  return { levels, cells };
}
function sectorSample(roots, i) {
  if (!roots.length) return Q.ZERO;
  if (i === 0) return roots[0].lo.sub(Q.ONE);
  if (i === roots.length) return roots[i - 1].hi.add(Q.ONE);
  return roots[i - 1].hi.add(roots[i].lo).div(new Q(2n));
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
function sameRoots(a, b) {
  return Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
    a.every((r, i) => compareAlgebraicRoots(r, b[i]) === 0);
}

/** Build a sign-invariant 2D CAD for the graph family p_i(x,y)=y-g_i(x). */
export function cadLinearGraphArrangement(polynomials, baseVariable, liftVariable, options = {}) {
  if (!Array.isArray(polynomials) || !polynomials.length ||
      typeof baseVariable !== "string" || typeof liftVariable !== "string" ||
      !baseVariable || !liftVariable || baseVariable === liftVariable ||
      isAtom(baseVariable) || isAtom(liftVariable))
    throw new MathError("서로 다른 두 일반 변수와 다항식 목록이 필요해요.");
  const graphs = polynomials.map((p) => {
    if (!(p instanceof Poly) || p.degreeIn(liftVariable) !== 1 ||
        !p.coeffsIn(liftVariable)[1]?.isConst() ||
        !p.coeffsIn(liftVariable)[1].constValue().isOne() ||
        [...p.vars(true)].some((v) => v !== baseVariable && v !== liftVariable) ||
        !isUnivariateRational(p.coeffsIn(liftVariable)[0], baseVariable))
      throw new MathError("2차원 그래프 CAD는 y - g(x) 꼴만 지원해요.");
    return p.coeffsIn(liftVariable)[0].neg();
  });

  const intersectionPolynomials = [];
  for (let i = 0; i < graphs.length; i++) for (let j = i + 1; j < graphs.length; j++) {
    const d = graphs[i].sub(graphs[j]);
    if (!d.isZero() && !d.isConst() &&
        !intersectionPolynomials.some((p) => p.equals(d) || p.equals(d.neg())))
      intersectionPolynomials.push(d);
  }
  const allRoots = [];
  for (const p of intersectionPolynomials) {
    const decomposition = univariateSignCells(p, baseVariable);
    allRoots.push(...algebraicRoots(p, baseVariable, decomposition));
  }
  const baseRoots = orderAlgebraicRoots(allRoots, options.maxRefinements ?? 256);
  const baseCells = [];

  for (let i = 0; i <= baseRoots.length; i++) {
    const xSample = sectorSample(baseRoots, i);
    const values = graphs.map((g) => {
      const value = g.subst(baseVariable, Poly.const(xSample));
      if (!value.isConst()) throw new MathError("유리수 기저 섹터의 그래프 값을 계산하지 못했어요.");
      return value.constValue();
    });
    baseCells.push({
      kind: "sector",
      leftRoot: i === 0 ? null : i - 1,
      rightRoot: i === baseRoots.length ? null : i,
      sample: xSample,
      fiber: rationalFiber(values),
    });
    if (i < baseRoots.length) {
      const fiber = cadLiftAlgebraicLinearFiber(
        polynomials, baseRoots[i], baseVariable, liftVariable, options,
      );
      baseCells.push({ kind: "section", rootIndex: i, fiber });
    }
  }
  return {
    type: "cad-linear-graph-arrangement",
    baseVariable, liftVariable, input: polynomials.slice(), graphs,
    intersectionPolynomials, baseRoots, baseCells,
  };
}

/** Kernel-side independent reconstruction of the restricted 2D CAD. */
export function verifyCadLinearGraphArrangement(cert) {
  try {
    if (!cert || cert.type !== "cad-linear-graph-arrangement") return false;
    const expected = cadLinearGraphArrangement(
      cert.input, cert.baseVariable, cert.liftVariable, cert.options || {},
    );
    if (expected.graphs.length !== cert.graphs?.length ||
        !expected.graphs.every((g, i) => g.equals(cert.graphs[i])) ||
        !expected.intersectionPolynomials.every((p, i) => p.equals(cert.intersectionPolynomials[i])) ||
        expected.intersectionPolynomials.length !== cert.intersectionPolynomials.length ||
        !sameRoots(expected.baseRoots, cert.baseRoots) ||
        expected.baseCells.length !== cert.baseCells?.length) return false;
    for (let i = 0; i < expected.baseCells.length; i++) {
      const a = expected.baseCells[i], b = cert.baseCells[i];
      if (!b || a.kind !== b.kind || a.leftRoot !== b.leftRoot ||
          a.rightRoot !== b.rightRoot || a.rootIndex !== b.rootIndex) return false;
      if (a.kind === "sector") {
        if (!sameQ(a.sample, b.sample) || !Array.isArray(b.fiber?.levels) ||
            a.fiber.levels.length !== b.fiber.levels.length ||
            a.fiber.levels.some((v, j) => !sameQ(v, b.fiber.levels[j])) ||
            !sameCells(a.fiber.cells, b.fiber.cells)) return false;
      } else {
        if (!sameRoots(a.fiber.roots, b.fiber?.roots) ||
            !sameCells(a.fiber.cells, b.fiber?.cells)) return false;
      }
    }
    return true;
  } catch { return false; }
}


function normalizeMonicGraph(polynomial, liftVariable, baseVariable) {
  if (!(polynomial instanceof Poly) || polynomial.degreeIn(liftVariable) !== 1 ||
      [...polynomial.vars(true)].some((v) => v !== liftVariable && v !== baseVariable))
    return null;
  const cs = polynomial.coeffsIn(liftVariable);
  if (!cs[1]?.isConst() || cs[1].constValue().isZero() ||
      !isUnivariateRational(cs[0], baseVariable)) return null;
  const leading = cs[1].constValue();
  return { graph: polynomial.scale(Q.ONE.div(leading)), orientation: leading.sign() };
}
function collectArrangementCells(arrangement) {
  const out = [];
  arrangement.baseCells.forEach((baseCell, baseIndex) => {
    baseCell.fiber.cells.forEach((fiberCell, fiberIndex) => {
      out.push({ signs: fiberCell.signs, baseIndex, fiberIndex });
    });
  });
  return out;
}
function checkImplicationSigns(arrangement, orientations, eqCount, ineqs, strictTarget) {
  const cells = collectArrangementCells(arrangement);
  for (const cell of cells) {
    const original = cell.signs.map((s, i) => s * orientations[i]);
    if (original.slice(0, eqCount).some((s) => s !== 0)) continue;
    const ineqSigns = original.slice(eqCount, eqCount + ineqs.length);
    if (ineqSigns.some((s, i) => ineqs[i].strict ? s <= 0 : s < 0)) continue;
    const targetSign = original[original.length - 1];
    if (strictTarget ? targetSign <= 0 : targetSign < 0)
      return { proved: false, violatingCell: { baseIndex: cell.baseIndex, fiberIndex: cell.fiberIndex, signs: original } };
  }
  return { proved: true };
}

/**
 * Prove a nonnegative polynomial under equality/inequality assumptions using
 * the exact 2D linear-graph CAD fragment. Unsupported inputs return null.
 */
export function cadProveLinearNonnegative(target, strict, H) {
  try {
    const eqs = H?.eqs || [];
    const ineqs = H?.ineqs || [];
    const all = [...eqs, ...ineqs.map((h) => h.poly), target];
    const vars = [...new Set(all.flatMap((p) => [...p.vars(true)]))].filter((v) => !isAtom(v)).sort();
    if (vars.length !== 2 || all.some((p) => [...p.vars(true)].some(isAtom))) return null;
    for (const liftVariable of vars) {
      const baseVariable = vars.find((v) => v !== liftVariable);
      const normalized = all.map((p) => normalizeMonicGraph(p, liftVariable, baseVariable));
      if (normalized.some((x) => !x)) continue;
      const graphs = normalized.map((x) => x.graph);
      const orientations = normalized.map((x) => x.orientation);
      const arrangement = cadLinearGraphArrangement(graphs, baseVariable, liftVariable);
      const result = checkImplicationSigns(arrangement, orientations, eqs.length, ineqs, strict);
      const certificate = {
        type: "cad-linear-nonnegative",
        target, strict, eqs: eqs.slice(),
        ineqs: ineqs.map((h) => ({ poly: h.poly, strict: !!h.strict })),
        arrangement,
      };
      return result.proved ? { proved: true, certificate } : { proved: false, ...result };
    }
    return null;
  } catch {
    return null;
  }
}

/** Verify the CAD-based implication without trusting claimed cell signs. */
export function verifyCadLinearNonnegativeCertificate(cert) {
  try {
    if (!cert || cert.type !== "cad-linear-nonnegative" ||
        !verifyCadLinearGraphArrangement(cert.arrangement)) return false;
    const H = { eqs: cert.eqs, ineqs: cert.ineqs };
    const expected = cadProveLinearNonnegative(cert.target, cert.strict, H);
    if (!expected?.proved) return false;
    const a = expected.certificate.arrangement;
    const b = cert.arrangement;
    return a.baseVariable === b.baseVariable && a.liftVariable === b.liftVariable &&
      a.input.length === b.input.length &&
      a.input.every((p, i) => p.equals(b.input[i]));
  } catch { return false; }
}
