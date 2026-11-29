// 다항식(Poly)과 분수식(RF = 다항식/다항식).
// 모든 식을 하나의 "표준형"으로 바꾸기 때문에, 두 식이 같은지 기계적으로 확인할 수 있습니다.
import { Q, MathError, isqrtExact } from "./rational.js";

const SEP = "\u0000";

// ---------- 원자(atom): √(...) 나 sin(x) 처럼 더 줄일 수 없는 덩어리 ----------
// 원자 이름 -> { fn: "sqrt" | "sin" | ..., arg: RF, label: 보기용 이름 }
export const atoms = new Map();
export const ATOM_PREFIX = "\u0001";

export function isAtom(name) {
  return name.startsWith(ATOM_PREFIX);
}

export function makeAtom(fn, arg, label) {
  const name = ATOM_PREFIX + fn + "(" + label + ")";
  if (!atoms.has(name)) atoms.set(name, { fn, arg, label });
  return name;
}

// ---------- 단항식 ----------
// mono: [[변수이름, 지수], ...] (이름순 정렬)
function monoKey(m) {
  return m.map(([v, e]) => v + "^" + e).join(SEP);
}

function monoMul(a, b) {
  const out = new Map(a);
  for (const [v, e] of b) out.set(v, (out.get(v) || 0) + e);
  return [...out.entries()].filter(([, e]) => e !== 0).sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
}

function monoDeg(m) {
  let d = 0;
  for (const [v, e] of m) if (!isAtom(v)) d += e;
  return d;
}

/** 보여주기 좋은 순서: 차수가 높은 항 먼저, 같으면 알파벳 순으로 앞 글자의 지수가 큰 것 먼저. */
export function monoCmpDisplay(a, b) {
  const da = monoDeg(a);
  const db = monoDeg(b);
  if (da !== db) return db - da;
  return monoCmpLex(a, b, true);
}

/** 사전식 순서(나눗셈용). 반환값 < 0 이면 a 가 더 "큼"(앞에 옴). */
function monoCmpLex(a, b, atomsLast = false) {
  const ea = new Map(a);
  const eb = new Map(b);
  const names = [...new Set([...ea.keys(), ...eb.keys()])].sort((x, y) => {
    if (atomsLast && isAtom(x) !== isAtom(y)) return isAtom(x) ? 1 : -1;
    return x < y ? -1 : x > y ? 1 : 0;
  });
  for (const v of names) {
    const d = (eb.get(v) || 0) - (ea.get(v) || 0);
    if (d !== 0) return d;
  }
  return 0;
}

// ---------- 다항식 ----------
export class Poly {
  constructor(terms = new Map()) {
    this.terms = terms; // key -> { m, c }
  }
  static const(q) {
    q = Q.of(q);
    const t = new Map();
    if (!q.isZero()) t.set("", { m: [], c: q });
    return new Poly(t);
  }
  static var(name) {
    const m = [[name, 1]];
    return new Poly(new Map([[monoKey(m), { m, c: Q.ONE }]]));
  }
  static fromTerms(list) {
    const p = new Poly();
    for (const { m, c } of list) p._addTerm(m, c);
    return p;
  }
  _addTerm(m, c) {
    if (c.isZero()) return;
    const k = monoKey(m);
    const cur = this.terms.get(k);
    if (cur) {
      const s = cur.c.add(c);
      if (s.isZero()) this.terms.delete(k);
      else this.terms.set(k, { m, c: s });
    } else this.terms.set(k, { m, c });
  }
  clone() {
    return new Poly(new Map(this.terms));
  }
  isZero() {
    return this.terms.size === 0;
  }
  isConst() {
    return this.terms.size === 0 || (this.terms.size === 1 && this.terms.has(""));
  }
  constValue() {
    return this.terms.get("")?.c ?? Q.ZERO;
  }
  add(o) {
    const p = this.clone();
    for (const { m, c } of o.terms.values()) p._addTerm(m, c);
    return p;
  }
  neg() {
    return this.scale(Q.ONE.neg());
  }
  sub(o) {
    return this.add(o.neg());
  }
  scale(q) {
    if (q.isZero()) return new Poly();
    const t = new Map();
    for (const [k, { m, c }] of this.terms) t.set(k, { m, c: c.mul(q) });
    return new Poly(t);
  }
  mul(o) {
    if (this.terms.size * o.terms.size > 200000) throw new MathError("식이 너무 커져서 계산을 멈췄어요.");
    const p = new Poly();
    for (const a of this.terms.values())
      for (const b of o.terms.values()) p._addTerm(monoMul(a.m, b.m), a.c.mul(b.c));
    return p._reduceAtoms();
  }
  pow(k) {
    if (k < 0) throw new MathError("다항식의 음수 거듭제곱은 분수식으로 계산해야 해요.");
    if (k > 1000) throw new MathError("지수가 너무 커요.");
    let r = Poly.const(1);
    let b = this;
    while (k > 0) {
      if (k & 1) r = r.mul(b);
      k >>= 1;
      if (k) b = b.mul(b);
    }
    return r;
  }
  /** √a·√a = a 처럼 제곱근 원자의 지수를 줄입니다. */
  _reduceAtoms() {
    let changed = false;
    for (const { m } of this.terms.values()) {
      if (m.some(([v, e]) => e >= 2 && atoms.get(v)?.fn === "sqrt")) {
        changed = true;
        break;
      }
    }
    if (!changed) return this;
    let out = new Poly();
    for (const { m, c } of this.terms.values()) {
      let factor = Poly.const(c);
      const rest = [];
      for (const [v, e] of m) {
        const at = atoms.get(v);
        if (at?.fn === "sqrt" && e >= 2) {
          factor = factor.mul(at.arg.num.pow(Math.floor(e / 2)));
          if (e % 2) rest.push([v, 1]);
        } else rest.push([v, e]);
      }
      out = out.add(factor.mul(Poly.fromTerms([{ m: rest, c: Q.ONE }])));
    }
    return out;
  }
  vars(includeAtoms = false) {
    const s = new Set();
    for (const { m } of this.terms.values())
      for (const [v] of m) {
        if (isAtom(v)) {
          if (includeAtoms) s.add(v);
          else for (const w of atoms.get(v).arg.vars()) s.add(w);
        } else s.add(v);
      }
    return s;
  }
  degreeIn(v) {
    let d = 0;
    for (const { m } of this.terms.values()) for (const [w, e] of m) if (w === v) d = Math.max(d, e);
    return d;
  }
  totalDegree() {
    let d = 0;
    for (const { m } of this.terms.values()) d = Math.max(d, monoDeg(m));
    return d;
  }
  /** v 에 대한 계수들: [상수항, 1차 계수, 2차 계수, ...] (각각 Poly) */
  coeffsIn(v) {
    const n = this.degreeIn(v);
    const cs = Array.from({ length: n + 1 }, () => new Poly());
    for (const { m, c } of this.terms.values()) {
      const e = m.find(([w]) => w === v)?.[1] ?? 0;
      cs[e]._addTerm(
        m.filter(([w]) => w !== v),
        c,
      );
    }
    return cs;
  }
  /** v 자리에 다항식 s 를 넣습니다. */
  subst(v, s) {
    let out = new Poly();
    const cache = new Map();
    const powS = (e) => {
      if (!cache.has(e)) cache.set(e, s.pow(e));
      return cache.get(e);
    };
    for (const { m, c } of this.terms.values()) {
      const e = m.find(([w]) => w === v)?.[1] ?? 0;
      const rest = Poly.fromTerms([{ m: m.filter(([w]) => w !== v), c }]);
      out = out.add(e ? rest.mul(powS(e)) : rest);
    }
    return out;
  }
  /** 화면 표시 순서로 정렬된 항 목록 */
  sortedTerms() {
    return [...this.terms.values()].sort((a, b) => monoCmpDisplay(a.m, b.m));
  }
  leadingTerm() {
    let best = null;
    for (const t of this.terms.values()) if (!best || monoCmpLex(t.m, best.m) < 0) best = t;
    return best;
  }
  /** 모든 계수가 유리수이고 변수 하나뿐이면 그 변수 이름 */
  univariateVar() {
    const vs = this.vars(true);
    if (vs.size !== 1) return null;
    const [v] = vs;
    return isAtom(v) ? null : v;
  }
  /** 숫자 대입 계산 */
  evalNum(values) {
    let s = 0;
    for (const { m, c } of this.terms.values()) {
      let t = c.toNumber();
      for (const [v, e] of m) t *= Math.pow(numValue(v, values), e);
      s += t;
    }
    return s;
  }
  equals(o) {
    return this.sub(o).isZero();
  }
}

function numValue(v, values) {
  if (isAtom(v)) {
    const at = atoms.get(v);
    const x = at.arg.evalNum(values);
    const f = NUMERIC_FNS[at.fn];
    if (!f) return NaN;
    return f(x);
  }
  if (values && v in values) return values[v];
  if (v === "π") return Math.PI;
  if (v === "e") return Math.E;
  return NaN;
}

export const NUMERIC_FNS = {
  sqrt: Math.sqrt,
  sin: Math.sin,
  cos: Math.cos,
  tan: Math.tan,
  asin: Math.asin,
  acos: Math.acos,
  atan: Math.atan,
  ln: Math.log,
  log: Math.log10,
  log2: Math.log2,
  exp: Math.exp,
  abs: Math.abs,
};

function monoDivides(a, b) {
  // a 가 b 를 나누는지 (b / a)
  const eb = new Map(b);
  for (const [v, e] of a) if ((eb.get(v) || 0) < e) return null;
  const out = new Map(eb);
  for (const [v, e] of a) out.set(v, out.get(v) - e);
  return [...out.entries()].filter(([, e]) => e !== 0).sort((x, y) => (x[0] < y[0] ? -1 : 1));
}

/** a 를 b 로 나누어 떨어지면 몫, 아니면 null */
export function divExact(a, b) {
  if (b.isZero()) return null;
  let r = a;
  let q = new Poly();
  const lb = b.leadingTerm();
  for (let guard = 0; !r.isZero(); guard++) {
    if (guard > 5000) return null;
    const lr = r.leadingTerm();
    const m = monoDivides(lb.m, lr.m);
    if (!m) return null;
    const t = Poly.fromTerms([{ m, c: lr.c.div(lb.c) }]);
    q = q.add(t);
    r = r.sub(t.mul(b));
  }
  return q;
}

// ---------- 한 변수 다항식 (계수 배열) ----------
/** Poly -> 유리수 계수 배열 [a0, a1, ...] (변수 v 하나만 있을 때) */
export function toCoeffArray(p, v) {
  return p.coeffsIn(v).map((c) => {
    if (!c.isConst()) return null;
    return c.constValue();
  });
}

export function fromCoeffArray(cs, v) {
  let p = new Poly();
  cs.forEach((c, i) => {
    if (!c.isZero()) p._addTerm(i ? [[v, i]] : [], c);
  });
  return p;
}

export function trimArr(a) {
  a = a.slice();
  while (a.length && a[a.length - 1].isZero()) a.pop();
  return a;
}

/** 한 변수 다항식 나눗셈: [몫, 나머지] */
export function divArr(a, b) {
  a = trimArr(a);
  b = trimArr(b);
  if (!b.length) throw new MathError("0으로 나눌 수 없어요.");
  if (a.length < b.length) return [[], a];
  const q = Array.from({ length: a.length - b.length + 1 }, () => Q.ZERO);
  const r = a.slice();
  const lead = b[b.length - 1];
  for (let k = a.length - b.length; k >= 0; k--) {
    const c = r[k + b.length - 1].div(lead);
    q[k] = c;
    for (let i = 0; i < b.length; i++) r[k + i] = r[k + i].sub(c.mul(b[i]));
  }
  return [trimArr(q), trimArr(r.slice(0, b.length - 1))];
}

export function gcdArr(a, b) {
  a = trimArr(a);
  b = trimArr(b);
  while (b.length) {
    const [, r] = divArr(a, b);
    a = b;
    b = r;
  }
  if (!a.length) return a;
  const lc = a[a.length - 1];
  return a.map((c) => c.div(lc));
}

// ---------- 분수식 ----------
export class RF {
  constructor(num, den = Poly.const(1)) {
    this.num = num;
    this.den = den;
  }
  static const(q) {
    return new RF(Poly.const(q));
  }
  static var(name) {
    return new RF(Poly.var(name));
  }
  static of(num, den) {
    return new RF(num, den).normalize();
  }
  normalize() {
    let { num, den } = this;
    if (den.isZero()) throw new MathError("0으로 나눌 수 없어요.", "분모가 0이 되는 식이에요.");
    if (num.isZero()) return new RF(new Poly());
    if (den.isConst()) return new RF(num.scale(Q.ONE.div(den.constValue())));
    const q = divExact(num, den);
    if (q) return new RF(q);
    // 한 변수끼리면 최대공약수로 약분
    const v = den.univariateVar();
    if (v && num.vars(true).size <= 1 && (num.isConst() || num.univariateVar() === v)) {
      const g = gcdArr(toCoeffArray(num, v), toCoeffArray(den, v));
      if (g.length > 1) {
        num = fromCoeffArray(divArr(toCoeffArray(num, v), g)[0], v);
        den = fromCoeffArray(divArr(toCoeffArray(den, v), g)[0], v);
      }
    }
    // 공통 단항식 약분 (x^2/(x·y) -> x/y)
    const minE = new Map();
    let first = true;
    for (const p of [num, den])
      for (const { m } of p.terms.values()) {
        const em = new Map(m.filter(([w]) => !isAtom(w)));
        if (first) {
          for (const [w, e] of em) minE.set(w, e);
          first = false;
        } else for (const w of [...minE.keys()]) minE.set(w, Math.min(minE.get(w), em.get(w) || 0));
      }
    const common = [...minE.entries()].filter(([, e]) => e > 0);
    if (common.length) {
      num = divExact(num, Poly.fromTerms([{ m: common, c: Q.ONE }]));
      den = divExact(den, Poly.fromTerms([{ m: common, c: Q.ONE }]));
      if (den.isConst()) return new RF(num.scale(Q.ONE.div(den.constValue())));
    }
    // 분모의 맨 앞 계수를 1로
    const lc = den.sortedTerms()[0].c;
    if (!lc.isOne()) {
      num = num.scale(Q.ONE.div(lc));
      den = den.scale(Q.ONE.div(lc));
    }
    return new RF(num, den);
  }
  isPoly() {
    return this.den.isConst();
  }
  isZero() {
    return this.num.isZero();
  }
  isConst() {
    return this.num.isConst() && this.den.isConst();
  }
  constValue() {
    return this.num.constValue().div(this.den.constValue());
  }
  add(o) {
    if (this.den.equals(o.den)) return RF.of(this.num.add(o.num), this.den);
    return RF.of(this.num.mul(o.den).add(o.num.mul(this.den)), this.den.mul(o.den));
  }
  sub(o) {
    return this.add(o.neg());
  }
  neg() {
    return new RF(this.num.neg(), this.den);
  }
  mul(o) {
    return RF.of(this.num.mul(o.num), this.den.mul(o.den));
  }
  div(o) {
    if (o.isZero()) throw new MathError("0으로 나눌 수 없어요.");
    return RF.of(this.num.mul(o.den), this.den.mul(o.num));
  }
  pow(k) {
    if (k >= 0) return RF.of(this.num.pow(k), this.den.pow(k));
    if (this.isZero()) throw new MathError("0의 음수 거듭제곱은 정의되지 않아요.");
    return RF.of(this.den.pow(-k), this.num.pow(-k));
  }
  equals(o) {
    return this.num.mul(o.den).sub(o.num.mul(this.den)).isZero();
  }
  vars() {
    const s = this.num.vars();
    for (const v of this.den.vars()) s.add(v);
    return s;
  }
  subst(v, s) {
    // s 는 RF
    const n = this.num.degreeIn(v);
    const d = this.den.degreeIn(v);
    if (n === 0 && d === 0) return this;
    const k = Math.max(n, d);
    // P(s.num/s.den) = P~(s.num, s.den)/s.den^deg
    const homog = (p) => {
      let out = new Poly();
      p.coeffsIn(v).forEach((c, i) => {
        if (!c.isZero()) out = out.add(c.mul(s.num.pow(i)).mul(s.den.pow(k - i)));
      });
      return out;
    };
    return RF.of(homog(this.num), homog(this.den));
  }
  evalNum(values) {
    return this.num.evalNum(values) / this.den.evalNum(values);
  }
}

// ---------- 제곱근 ----------
function squarePart(n) {
  // n = s^2 * t 로 나눔 (작은 소수로만 시도)
  let s = 1n;
  let t = n;
  for (let p = 2n; p * p <= t && p < 100000n; p++) {
    while (t % (p * p) === 0n) {
      t /= p * p;
      s *= p;
    }
  }
  const r = isqrtExact(t);
  if (r !== null) return [s * r, 1n];
  return [s, t];
}

/** √x (x 는 RF). labelOf 는 Poly -> 보기용 문자열 */
export function sqrtRF(x, labelOf) {
  if (x.isConst()) {
    const c = x.constValue();
    if (c.sign() < 0) throw new MathError("실수 범위에서 음수의 제곱근은 없어요.", "예: √(-4) 는 실수가 아니에요.");
    if (c.isZero()) return RF.const(0);
    // √(n/d) = √(n·d)/d
    const [s, t] = squarePart(c.n * c.d);
    const coef = new Q(s, c.d);
    if (t === 1n) return RF.const(coef);
    const inner = RF.const(new Q(t));
    return new RF(Poly.var(makeAtom("sqrt", inner, t.toString()))).mul(RF.const(coef));
  }
  // √(p/q) = √(p·q)/q
  let P = x.num.mul(x.den);
  // 상수 인수 중 제곱인 부분 꺼내기
  const terms = P.sortedTerms();
  const lead = terms[0].c;
  let k = lead.abs();
  for (const t of terms) k = gcdQ(k, t.c);
  const inner = P.scale(Q.ONE.div(k));
  const [s, t] = squarePart(k.n * k.d);
  const outer = new Q(s, k.d);
  let innerP = inner.scale(new Q(t));
  // 완전제곱 다항식이면 바로 (x^2+2x+1 -> x+1 은 부호 문제로 하지 않음)
  const atom = makeAtom("sqrt", new RF(innerP), labelOf(innerP));
  return new RF(Poly.var(atom)).mul(RF.const(outer)).div(new RF(x.den));
}

function gcdQ(a, b) {
  // 두 유리수의 "최대공약수" (분자 gcd / 분모 lcm)
  const g = (x, y) => {
    x = x < 0n ? -x : x;
    y = y < 0n ? -y : y;
    while (y) [x, y] = [y, x % y];
    return x;
  };
  const n = g(a.n, b.n);
  const d = (a.d * b.d) / g(a.d, b.d);
  return new Q(n || 1n, d);
}

/** 어떤 변수/원자가 들어있지 않은 순수한 유리수인가 */
export function rfConst(x) {
  return x.isConst() ? x.constValue() : null;
}
