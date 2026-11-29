// 정확한 유리수(분수) 계산. 0.1 + 0.2 같은 계산도 오차 없이 3/10 으로 다룹니다.

const babs = (a) => (a < 0n ? -a : a);

export function bgcd(a, b) {
  a = babs(a);
  b = babs(b);
  while (b) [a, b] = [b, a % b];
  return a;
}

export class Q {
  constructor(n, d = 1n) {
    if (typeof n === "number") n = BigInt(n);
    if (typeof d === "number") d = BigInt(d);
    if (d === 0n) throw new MathError("0으로 나눌 수 없어요.");
    if (d < 0n) {
      n = -n;
      d = -d;
    }
    const g = bgcd(n, d) || 1n;
    this.n = n / g;
    this.d = d / g;
  }
  static of(x) {
    return x instanceof Q ? x : new Q(x);
  }
  /** "3", "0.25", "1.5e3" 같은 문자열을 정확한 분수로 바꿉니다. */
  static parse(s) {
    const m = /^(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$/.exec(s);
    if (!m) throw new MathError(`숫자 '${s}'를 읽을 수 없어요.`);
    const int = m[1] || "0";
    const frac = m[2] || "";
    let n = BigInt(int + frac);
    let d = 10n ** BigInt(frac.length);
    const e = m[3] ? Number(m[3]) : 0;
    if (e > 0) n *= 10n ** BigInt(e);
    if (e < 0) d *= 10n ** BigInt(-e);
    return new Q(n, d);
  }
  add(o) {
    return new Q(this.n * o.d + o.n * this.d, this.d * o.d);
  }
  sub(o) {
    return new Q(this.n * o.d - o.n * this.d, this.d * o.d);
  }
  mul(o) {
    return new Q(this.n * o.n, this.d * o.d);
  }
  div(o) {
    if (o.n === 0n) throw new MathError("0으로 나눌 수 없어요.");
    return new Q(this.n * o.d, this.d * o.n);
  }
  neg() {
    return new Q(-this.n, this.d);
  }
  pow(k) {
    // k 는 정수(Number)
    if (k === 0) return Q.ONE;
    if (k < 0) return Q.ONE.div(this).pow(-k);
    if (k > 100000) throw new MathError("지수가 너무 커요.");
    return new Q(this.n ** BigInt(k), this.d ** BigInt(k));
  }
  isZero() {
    return this.n === 0n;
  }
  isOne() {
    return this.n === 1n && this.d === 1n;
  }
  isInt() {
    return this.d === 1n;
  }
  sign() {
    return this.n > 0n ? 1 : this.n < 0n ? -1 : 0;
  }
  eq(o) {
    return this.n === o.n && this.d === o.d;
  }
  cmp(o) {
    const x = this.n * o.d - o.n * this.d;
    return x > 0n ? 1 : x < 0n ? -1 : 0;
  }
  abs() {
    return this.n < 0n ? this.neg() : this;
  }
  toNumber() {
    return Number(this.n) / Number(this.d);
  }
  toString() {
    return this.d === 1n ? this.n.toString() : `${this.n}/${this.d}`;
  }
}
Q.ZERO = new Q(0n);
Q.ONE = new Q(1n);

/** 사용자에게 보여줄 친절한 오류. */
// ---------- 시간 제한: 한 문장 계산이 너무 길면 멈춤 (브라우저가 굳지 않게) ----------
let deadline = Infinity;
let ticks = 0;
export function setDeadline(ms) {
  deadline = ms === null ? Infinity : Date.now() + ms;
  ticks = 0;
}
/** 무거운 반복문 안에서 자주 부름. 시간을 넘기면 MathError */
export function tick() {
  if (++ticks & 1023) return;
  checkTime();
}
export function checkTime() {
  if (Date.now() > deadline) {
    throw new MathError("계산이 너무 오래 걸려서 멈췄어요.", "식을 더 간단히 하거나, 범위·차수를 줄여 보세요.");
  }
}

export class MathError extends Error {
  constructor(message, hint, pos) {
    super(message);
    this.hint = hint || null;
    this.pos = pos;
  }
}

/** 정수 n 이 완전제곱수면 제곱근을, 아니면 null. */
export function isqrtExact(n) {
  if (n < 0n) return null;
  if (n < 2n) return n;
  let x = BigInt(Math.floor(Math.sqrt(Number(n))));
  // 큰 수에서 부동소수 오차를 보정
  while (x * x > n) x--;
  while ((x + 1n) * (x + 1n) <= n) x++;
  return x * x === n ? x : null;
}

/** 소인수분해: [[소수, 지수], ...] */
export function primeFactors(n) {
  n = babs(n);
  const out = [];
  if (n < 2n) return out;
  let steps = 0;
  for (let p = 2n; p * p <= n; p += p === 2n ? 1n : 2n) {
    if (++steps > 5_000_000) throw new MathError("수가 너무 커서 소인수분해를 끝낼 수 없어요.");
    let k = 0;
    while (n % p === 0n) {
      n /= p;
      k++;
    }
    if (k) out.push([p, k]);
  }
  if (n > 1n) out.push([n, 1]);
  return out;
}

/** 정수의 양의 약수 목록 (작은 수에만). */
export function divisors(n) {
  n = babs(n);
  if (n === 0n) return [];
  const pf = primeFactors(n);
  let ds = [1n];
  for (const [p, k] of pf) {
    const next = [];
    for (const d of ds) {
      let m = 1n;
      for (let i = 0; i <= k; i++) {
        next.push(d * m);
        m *= p;
      }
    }
    ds = next;
    if (ds.length > 20000) throw new MathError("약수가 너무 많아요.");
  }
  return ds.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
}
