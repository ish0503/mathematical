// 검증 커널: 증명서가 맞는지 "다시 계산해서" 확인하는 작은 코드.
// 증명을 찾는 쪽(탐색기)이 아무리 복잡해도, 여기서 통과한 증명만 '커널 검증'으로 표시합니다.
// 믿어야 하는 것은 이 파일과 유리수·다항식 산술(rational.js, poly.js)뿐이에요.
import { Poly } from "./poly.js";
import { verifySturmCertificate } from "./real.js";
import { cadProjection } from "./cad.js";
import { verifyCadRationalFiberCertificate } from "./cad-lift.js";
import { verifyCadAlgebraicLinearFiberCertificate } from "./cad-algebraic.js";
import { verifyCadLinearGraphArrangement, verifyCadLinearNonnegativeCertificate } from "./cad-linear.js";
import { verifyAlgebraicFiberSturmCertificate } from "./algebraic-field.js";
import { verifyCadAlgebraicFiberCertificate } from "./cad-algebraic-fiber.js";
import { verifyCad2DCertificate, verifyCad2DNonnegativeCertificate } from "./cad-2d.js";
import { verifyAlgebraicRoot, signAtAlgebraicRoot, verifyAlgebraicOperation } from "./algebraic.js";

const prod = (ps) => ps.reduce((a, b) => a.mul(b), Poly.const(1));

/**
 * 증명서 종류
 *  { type: "zero", poly }                                  poly = 0
 *  { type: "ideal", target, gens, cofs }                   target = Σ cofs[i]·gens[i]
 *  { type: "psatz", target, terms, ineqs, gens, cofs, strict }
 *      target = Σ c·Π sq²·Π ineqs[h].poly + Σ cofs[i]·gens[i],  c ≥ 0
 *      strict 이면 어떤 항이 c > 0 이고 제곱이 없고 모든 가정이 엄격(> 0)해야 함
 */
export function kernelCheck(cert) {
  try {
    switch (cert.type) {
      case "cad-2d":
        return verifyCad2DCertificate(cert);
      case "cad-2d-nonnegative":
        return verifyCad2DNonnegativeCertificate(cert);
      case "cad-rational-fiber":
        return verifyCadRationalFiberCertificate(cert);
      case "cad-algebraic-linear-fiber":
        return verifyCadAlgebraicLinearFiberCertificate(cert);
      case "cad-linear-graph-arrangement":
        return verifyCadLinearGraphArrangement(cert);
      case "cad-linear-nonnegative":
        return verifyCadLinearNonnegativeCertificate(cert);
      case "cad-projection": {
        const expected = cadProjection(cert.input, cert.variableOrder, cert.options || {});
        if (!cert.projection || expected.levels.length !== cert.projection.levels?.length) return false;
        const sameSet = (a, b) => Array.isArray(a) && Array.isArray(b) && a.length === b.length &&
          a.every((p) => p instanceof Poly && b.some((q) => q instanceof Poly && p.equals(q)));
        return expected.levels.every((level, i) =>
          level.eliminated === cert.projection.levels[i].eliminated &&
          sameSet(level.polynomials, cert.projection.levels[i].polynomials)) &&
          sameSet(expected.base, cert.projection.base);
      }
      case "algebraic-fiber-sturm":
        return verifyAlgebraicFiberSturmCertificate(cert);
      case "cad-algebraic-fiber":
        return verifyCadAlgebraicFiberCertificate(cert);
      case "algebraic-root":
        return verifyAlgebraicRoot(cert.root);
      case "algebraic-add":
        return verifyAlgebraicOperation("add", cert.left, cert.right, cert.result, cert.options || {});
      case "algebraic-multiply":
        return verifyAlgebraicOperation("multiply", cert.left, cert.right, cert.result, cert.options || {});
      case "algebraic-inverse":
        return verifyAlgebraicOperation("inverse", cert.input, null, cert.result, cert.options || {});
      case "algebraic-sign":
        return verifyAlgebraicRoot(cert.root) &&
          signAtAlgebraicRoot(cert.root, cert.target) === cert.sign;
      case "sturm":
        return verifySturmCertificate(cert.poly, cert.variable, cert.decomposition);
      case "zero":
        return cert.poly.isZero();
      case "ideal": {
        let s = new Poly();
        cert.gens.forEach((g, i) => (s = s.add(cert.cofs[i].mul(g))));
        return cert.target.sub(s).isZero();
      }
      case "gram": {
        const n = cert.basis.length;
        if (!n || n > 40 || cert.gram.length !== n || cert.gram.some((row) => row.length !== n)) return false;
        const zero = () => cert.gram[0][0].sub(cert.gram[0][0]);
        const reconstructed = Array.from({ length: n }, () => Array.from({ length: n }, zero));
        for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
          if (!cert.gram[i][j].sub(cert.gram[j][i]).isZero()) return false;
        }
        for (const term of cert.decomposition) {
          if (term.weight.sign() < 0 || term.vector.length !== n) return false;
          for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
            if (!term.vector[i].isZero() && !term.vector[j].isZero())
              reconstructed[i][j] = reconstructed[i][j].add(term.weight.mul(term.vector[i]).mul(term.vector[j]));
          }
        }
        let polynomial = new Poly();
        for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
          if (!cert.gram[i][j].isZero())
            polynomial = polynomial.add(cert.basis[i].mul(cert.basis[j]).scale(cert.gram[i][j]));
          if (!reconstructed[i][j].sub(cert.gram[i][j]).isZero()) return false;
        }
        return cert.target.sub(polynomial).isZero();
      }
      case "psatz": {
        let s = new Poly();
        let strictOk = false;
        for (const t of cert.terms) {
          if (t.c.sign() < 0) return false;
          for (const h of t.hyps) if (!cert.ineqs[h]) return false;
          const term = prod(t.sq.map((q) => q.mul(q)))
            .mul(prod(t.hyps.map((h) => cert.ineqs[h].poly)))
            .scale(t.c);
          s = s.add(term);
          if (t.c.sign() > 0 && !t.sq.length && t.hyps.every((h) => cert.ineqs[h].strict)) strictOk = true;
        }
        (cert.gens || []).forEach((g, i) => (s = s.add(cert.cofs[i].mul(g))));
        if (!cert.target.sub(s).isZero()) return false;
        return !cert.strict || strictOk;
      }
    }
  } catch {
    return false;
  }
  return false;
}
