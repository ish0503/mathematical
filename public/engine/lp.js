// 정확한 유리수 단체법(Simplex, 1단계): A·x = b, x ≥ 0 인 x 를 찾습니다.
// 부등식 증명서(0 이상인 항들의 합)를 찾을 때 씁니다. 반올림 오차가 없어요.
import { Q, checkTime } from "./rational.js";

/**
 * cols: [Map(rowKey -> Q)], b: Map(rowKey -> Q)
 * 반환: 해 x (Q 배열) 또는 null
 */
export function feasible(cols, b, maxIter = 3000) {
  const keys = new Set(b.keys());
  for (const c of cols) for (const k of c.keys()) keys.add(k);
  const rows = [...keys];
  const R = rows.length;
  const n = cols.length;
  const W = n + R + 1; // 마지막 열 = 우변
  const T = [];
  for (let i = 0; i < R; i++) {
    const row = new Array(W).fill(Q.ZERO);
    const k = rows[i];
    let rhs = b.get(k) || Q.ZERO;
    const flip = rhs.sign() < 0;
    for (let j = 0; j < n; j++) {
      const v = cols[j].get(k);
      if (v) row[j] = flip ? v.neg() : v;
    }
    row[n + i] = Q.ONE;
    row[W - 1] = flip ? rhs.neg() : rhs;
    T.push(row);
  }
  const basis = rows.map((_, i) => n + i);
  // 목적: 인공변수 합 최소화. 축소비용 = -(행들의 합) (원래 변수 열에서)
  const obj = new Array(W).fill(Q.ZERO);
  for (let i = 0; i < R; i++) for (let j = 0; j < W; j++) if (j < n || j === W - 1) obj[j] = obj[j].sub(T[i][j]);
  for (let it = 0; it < maxIter; it++) {
    checkTime();
    // 들어갈 열: 축소비용이 음수인 가장 작은 번호 (Bland)
    let e = -1;
    for (let j = 0; j < n + R; j++)
      if (obj[j].sign() < 0) {
        e = j;
        break;
      }
    if (e < 0) break;
    let l = -1;
    let best = null;
    for (let i = 0; i < R; i++) {
      const a = T[i][e];
      if (a.sign() <= 0) continue;
      const ratio = T[i][W - 1].div(a);
      if (!best || ratio.cmp(best) < 0 || (ratio.cmp(best) === 0 && basis[i] < basis[l])) {
        best = ratio;
        l = i;
      }
    }
    if (l < 0) return null; // 무한 (1단계에서는 일어나지 않음)
    const piv = T[l][e];
    const prow = T[l].map((v) => (v.isZero() ? v : v.div(piv)));
    T[l] = prow;
    for (let i = 0; i < R; i++) {
      if (i === l) continue;
      const f = T[i][e];
      if (f.isZero()) continue;
      const row = T[i];
      for (let j = 0; j < W; j++) if (!prow[j].isZero()) row[j] = row[j].sub(f.mul(prow[j]));
    }
    const f = obj[e];
    for (let j = 0; j < W; j++) if (!prow[j].isZero()) obj[j] = obj[j].sub(f.mul(prow[j]));
    basis[l] = e;
  }
  // 목적값 = -obj[W-1]; 0 이어야 실행 가능
  if (!obj[W - 1].isZero()) return null;
  const x = new Array(n).fill(Q.ZERO);
  for (let i = 0; i < R; i++) if (basis[i] < n) x[basis[i]] = T[i][W - 1];
  // 인공변수가 기저에 0으로 남은 경우는 괜찮음
  return x;
}
