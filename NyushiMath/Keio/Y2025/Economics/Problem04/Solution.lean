module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 経済学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem04/README.md)

自然数 m，n，N は 1 以上の `ℕ` で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem04

/-- 曲線 y = -x² を表す関数。 -/
def f (x : ℝ) : ℝ := -x ^ 2

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 点 P は P_m：曲線上の点 (-p, -p²) における接線と直線 y = 2m の交点（ただ1つの共有点）。 -/
def IsP (p : ℝ) (m : ℕ) (P : ℝ × ℝ) : Prop :=
  tangent (-p) ∩ {X | X.2 = 2 * m} = {P}

/-- N は，P_m の x 座標が 1 以下となる自然数 m の最大値。 -/
def IsN (p : ℝ) (N : ℕ) : Prop :=
  IsGreatest {m : ℕ | 1 ≤ m ∧ ∃ P, IsP p m P ∧ P.1 ≤ 1} N

/-- a = 3n log₃ 6 - log₃ 2 + n。 -/
noncomputable def a (n : ℕ) : ℝ := 3 * n * Real.logb 3 6 - Real.logb 3 2 + n

/-- 交点 P_m は存在する。 -/
theorem exists_isP {p : ℝ} (hp : 0 < p) (m : ℕ) : ∃ P, IsP p m P := by
  sorry

/-- (1) P_m の x 座標は (2m - p²)/(2p)。 -/
theorem part1 {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : 1 ≤ m) {P : ℝ × ℝ} (hP : IsP p m P) :
    P.1 = (2 * m - p ^ 2) / (2 * p) := by
  sorry

/-- (2) N = 40 が成り立つ p（p > 0）の範囲は 8 ≤ p < -1 + √83。 -/
theorem part2 (p : ℝ) : (0 < p ∧ IsN p 40) ↔ p ∈ Set.Ico 8 (-1 + √83) := by
  sorry

/-- (3) 3^a の素因数分解は 3^a = 2^(3n - 1)・3^(4n)（n ≥ 1 なので 3n - 1 は自然数の引き算でよい）。 -/
theorem part3 {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ a n = ((2 ^ (3 * n - 1) * 3 ^ (4 * n) : ℕ) : ℝ) := by
  sorry

/-- p = 3^a のとき，P_m の x 座標が 1 以下となる m の最大値 N は存在する。 -/
theorem exists_isN {n : ℕ} (hn : 1 ≤ n) : ∃ N, IsN (3 ^ a n) N := by
  sorry

/-- (4) p = 3^a のとき，N < 2¹⁰⁰⁰ となる自然数 n の最大値は 53。（問題文の
1.58 < log₂ 3 < 1.59 は正しい不等式なので，仮定にせず証明の中で示す。） -/
theorem part4 : IsGreatest {n : ℕ | 1 ≤ n ∧ ∃ N, IsN (3 ^ a n) N ∧ N < 2 ^ 1000} 53 := by
  sorry

end NyushiMath.Keio.Y2025.Economics.Problem04
