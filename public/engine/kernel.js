// 검증 커널: 증명서가 맞는지 "다시 계산해서" 확인하는 작은 코드.
// 증명을 찾는 쪽(탐색기)이 아무리 복잡해도, 여기서 통과한 증명만 '커널 검증'으로 표시합니다.
// 믿어야 하는 것은 이 파일과 유리수·다항식 산술(rational.js, poly.js)뿐이에요.
import { Poly } from "./poly.js";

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
      case "zero":
        return cert.poly.isZero();
      case "ideal": {
        let s = new Poly();
        cert.gens.forEach((g, i) => (s = s.add(cert.cofs[i].mul(g))));
        return cert.target.sub(s).isZero();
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
