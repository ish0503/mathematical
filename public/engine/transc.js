// 초월함수의 표준형: 삼각함수, 지수, 로그.
// sin, cos 은 "기본 각"의 sin/cos 원자로 펼치고 sin² = 1 − cos² 로 줄입니다.
// 그래서 sin²x + cos²x = 1, sin 2x = 2 sin x cos x, sin(x + y) 공식 같은 항등식을 정확히 판정할 수 있어요.
import { Q, MathError, primeFactors } from "./rational.js";
import { Poly, RF, makeAtom, atoms, isAtom, rootConst, rootRF, IMAG } from "./poly.js";

let labelOf = null; // printer 와의 순환 import 를 피하려고 algebra.js 가 넣어 줌
export function setLabeler(f) {
  labelOf = f;
}
const lab = (rf) => labelOf(rf);

// ---------- 삼각함수 ----------
function basePair(uRF) {
  const label = lab(uRF);
  const sName = makeAtom("sin", uRF, label);
  const cName = makeAtom("cos", uRF, label);
  atoms.get(sName).partner = cName;
  atoms.get(cName).partner = sName;
  return [new RF(Poly.var(sName)), new RF(Poly.var(cName))];
}

/** 정확히 아는 값: sin(p/q·π), cos(p/q·π), q ∈ {1,2,3,4,6} */
function exactPi(q) {
  // q: 유리수 (π 의 계수). [sin, cos] RF 또는 null
  let t = new Q(((q.n % (2n * q.d)) + 2n * q.d) % (2n * q.d), q.d); // [0, 2)
  const d = t.d;
  if (![1n, 2n, 3n, 4n, 6n].includes(d)) return null;
  const deg = Number((t.n * 180n) / t.d); // 도 단위
  const s2 = (x) => rootConst(2, new Q(x), (p) => labelOf(new RF(p)));
  const half = RF.const(new Q(1n, 2n));
  const table = {
    0: [RF.const(0), RF.const(1)],
    30: [half, s2(3).mul(half)],
    45: [s2(2).mul(half), s2(2).mul(half)],
    60: [s2(3).mul(half), half],
    90: [RF.const(1), RF.const(0)],
  };
  const ref = deg % 180;
  const flip = deg >= 180 ? -1 : 1;
  let pair;
  if (ref <= 90) pair = table[ref];
  else {
    const [sv, cv] = table[180 - ref];
    pair = [sv, cv.neg()];
  }
  return flip < 0 ? [pair[0].neg(), pair[1].neg()] : pair;
}

function multiple(k, s, c) {
  // sin(k·u), cos(k·u)
  if (Math.abs(k) > 60) throw new MathError("각의 배수가 너무 커요.");
  let sk = RF.const(0);
  let ck = RF.const(1);
  for (let i = 0; i < Math.abs(k); i++) [sk, ck] = [sk.mul(c).add(ck.mul(s)), ck.mul(c).sub(sk.mul(s))];
  return k < 0 ? [sk.neg(), ck] : [sk, ck];
}

/** [sin(u), cos(u)] 를 표준형으로. u 가 다항식이 아니면 null */
export function sinCos(u) {
  if (!u.isPoly()) return null;
  const P = u.num.scale(Q.ONE.div(u.den.constValue()));
  let S = RF.const(0);
  let C = RF.const(1);
  const add = ([s2, c2]) => {
    [S, C] = [S.mul(c2).add(C.mul(s2)), C.mul(c2).sub(S.mul(s2))];
  };
  for (const { m, c } of P.terms.values()) {
    const isPi = m.length === 1 && m[0][0] === "π" && m[0][1] === 1;
    if (isPi) {
      const ex = exactPi(c);
      if (ex) {
        add(ex);
        continue;
      }
    }
    // 기본 각 = 단항식 / 분모, 배수 = 분자
    const k = Number(c.n);
    const base = Poly.fromTerms([{ m, c: new Q(1n, c.d) }]);
    if (!m.length && c.d === 1n) {
      const [s1, c1] = basePair(RF.const(1));
      add(multiple(k, s1, c1));
      continue;
    }
    const [s1, c1] = basePair(new RF(base));
    add(multiple(k, s1, c1));
  }
  return [S, C];
}

// ---------- 지수 ----------
/** c^x 에서 c 는 양의 유리수 또는 e, x 는 RF. 표준형: Π (소수^단항식) 원자 */
export function expRF(base, x) {
  // base: Q (양수) 또는 "e"
  if (!x.isPoly()) {
    return new RF(Poly.var(makeAtom("pow", x, `${base === "e" ? "e" : base.toString()}^(${lab(x)})`, { base })));
  }
  const P = x.num.scale(Q.ONE.div(x.den.constValue()));
  // 오일러 공식: e^(a + ib) = e^a (cos b + i sin b)
  if ([...P.vars(true)].includes(IMAG)) {
    const cs = P.coeffsIn(IMAG);
    const re = new RF(cs[0]);
    let im = new RF(cs[1] || new Poly());
    if (base !== "e") im = im.mul(lnRF(RF.const(base), () => ({ content: Q.ONE, factors: [] }), () => {}));
    const sc = sinCos(im);
    if (!sc) throw new MathError("이 꼴의 복소 지수는 아직 계산하지 못해요.");
    const [S, C] = sc;
    return expRF(base, re).mul(C.add(S.mul(RF.var(IMAG))));
  }
  let out = RF.const(1);
  const primes = base === "e" ? [["e", 1]] : (() => {
    const fs = [];
    for (const [p, e] of primeFactors(base.n)) fs.push([p, e]);
    for (const [p, e] of primeFactors(base.d)) fs.push([p, -e]);
    return fs;
  })();
  for (const { m, c } of P.terms.values()) {
    if (!m.length) {
      // 상수 지수
      if (base === "e") {
        if (c.isZero()) continue;
        if (c.d > 12n) throw new MathError("지수의 분모가 너무 커요.");
        let r = RF.var("e");
        if (c.d !== 1n) r = rootRF(Number(c.d), r, (p) => lab(new RF(p)));
        out = out.mul(r.pow(Number(c.n)));
      } else {
        const bc = base.pow(Number(c.n));
        out = out.mul(c.d === 1n ? RF.const(bc) : rootConst(Number(c.d), bc, (p) => lab(new RF(p))));
      }
      continue;
    }
    // e^(c·ln p) = p^c
    const lnAt = m.length === 1 && m[0][1] === 1 ? atoms.get(m[0][0]) : null;
    if (base === "e" && lnAt && lnAt.fn === "ln" && lnAt.arg.isConst() && Math.abs(Number(c.n)) <= 200) {
      const pc = lnAt.arg.constValue().pow(Number(c.n));
      out = out.mul(c.d === 1n ? RF.const(pc) : rootConst(Number(c.d), pc, (p) => lab(new RF(p))));
      continue;
    }
    const mono = Poly.fromTerms([{ m, c: new Q(1n, c.d) }]);
    for (const [p, e] of primes) {
      const at = new RF(Poly.var(expAtom(p, mono)));
      const k = Number(c.n) * e;
      if (Math.abs(k) > 200) throw new MathError("지수가 너무 커요.");
      out = out.mul(at.pow(k));
    }
  }
  return out;
}

function expAtom(p, monoPoly) {
  const label = `${p}^(${lab(new RF(monoPoly))})`;
  const pNum = p === "e" ? Math.E : Number(p);
  return makeAtom("exp", new RF(monoPoly), label, {
    base: p,
    eval: (vals) => Math.pow(pNum, new RF(monoPoly).evalNum(vals)),
  });
}

// ---------- 로그 ----------
/** ln(x): 양의 유리수는 소수의 ln 으로, 다항식은 인수의 ln 으로 나눕니다. conds 에 (인수 > 0) 조건을 기록. */
export function lnRF(x, factorPoly, addCond) {
  if (x.isConst()) {
    const q = x.constValue();
    if (q.sign() <= 0) throw new MathError("0 이하인 수의 로그는 정의되지 않아요.");
    let out = RF.const(0);
    for (const [p, e] of primeFactors(q.n)) out = out.add(lnAtom(Poly.const(new Q(p))).mul(RF.const(e)));
    for (const [p, e] of primeFactors(q.d)) out = out.sub(lnAtom(Poly.const(new Q(p))).mul(RF.const(e)));
    return out;
  }
  // exp 원자의 곱이면 지수를 꺼냄: ln(e^u) = u, ln(2^u) = u·ln2
  const single = x.isPoly() && x.num.terms.size === 1 ? x.num.sortedTerms()[0] : null;
  if (single && single.m.every(([v]) => atoms.get(v)?.fn === "exp")) {
    let out = lnRF(RF.const(single.c.abs().isZero() ? Q.ONE : single.c.abs()), factorPoly, addCond);
    if (single.c.sign() < 0) throw new MathError("음수의 로그는 정의되지 않아요.");
    for (const [v, e] of single.m) {
      const at = atoms.get(v);
      const lnb = at.base === "e" ? RF.const(1) : lnAtom(Poly.const(new Q(at.base)));
      out = out.add(at.arg.mul(lnb).mul(RF.const(e)));
    }
    return out;
  }
  addCond(x, ">");
  let out = RF.const(0);
  for (const [P, sign] of [
    [x.num, 1],
    [x.den, -1],
  ]) {
    if (P.isConst()) {
      out = out.add(lnRF(RF.const(P.constValue().abs()), factorPoly, addCond).mul(RF.const(sign)));
      continue;
    }
    const fz = factorPoly(P);
    let c = fz.content;
    for (const f of fz.factors) {
      // 부호는 조건(x > 0)이 보장하므로, 인수가 음수로 시작하면 함께 뒤집음
      let fp = f.poly;
      if (f.mult % 2 === 0) {
        // ln(u²) = 2ln|u| -> 원자 ln|u|
        out = out.add(lnAtom(fp, true).mul(RF.const(f.mult * sign)));
        continue;
      }
      out = out.add(lnAtom(fp).mul(RF.const(f.mult * sign)));
    }
    if (c.sign() < 0) c = c.neg();
    if (!c.isOne()) out = out.add(lnRF(RF.const(c), factorPoly, addCond).mul(RF.const(sign)));
  }
  return out;
}

/** ln|x| : 인수마다 ln|인수| 원자로 */
export function lnAbsRF(x, factorPoly) {
  if (x.isConst()) return lnRF(RF.const(x.constValue().abs()), factorPoly, () => {});
  let out = RF.const(0);
  for (const [P, sign] of [
    [x.num, 1],
    [x.den, -1],
  ]) {
    if (P.isConst()) {
      out = out.add(lnRF(RF.const(P.constValue().abs()), factorPoly, () => {}).mul(RF.const(sign)));
      continue;
    }
    const fz = factorPoly(P);
    for (const f of fz.factors) out = out.add(lnAtom(f.poly, true).mul(RF.const(f.mult * sign)));
    const c = fz.content.abs();
    if (!c.isOne()) out = out.add(lnRF(RF.const(c), factorPoly, () => {}).mul(RF.const(sign)));
  }
  return out;
}

export function lnAtom(P, absolute = false) {
  if (P.terms.size === 1 && P.sortedTerms()[0].c.isOne() && P.sortedTerms()[0].m.length === 1 && P.sortedTerms()[0].m[0][0] === "e") {
    return RF.const(P.sortedTerms()[0].m[0][1]);
  }
  const label = (absolute ? "|" : "") + lab(new RF(P)) + (absolute ? "|" : "");
  const name = makeAtom(absolute ? "lnabs" : "ln", new RF(P), label, absolute ? { eval: (v) => Math.log(Math.abs(new RF(P).evalNum(v))) } : {});
  return new RF(Poly.var(name));
}

export function isTrigAtom(v) {
  const at = atoms.get(v);
  return !!at && (at.fn === "sin" || at.fn === "cos");
}
export { isAtom };
