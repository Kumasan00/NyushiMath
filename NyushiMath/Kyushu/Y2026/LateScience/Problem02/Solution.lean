module

public import Mathlib

/-!
# 九州大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem02

open Filter Topology Real Set

/-- (1) x ≥ 0 のとき sin x ≥ x - x³/6。 -/
theorem part1 (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  sorry

/-- a_n は 0 < x < π/2 における方程式 sin x = 1/n の解（n = 1 では解がないので，n ≥ 2 で定める）。 -/
def IsA (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → a n ∈ Ioo 0 (π / 2) ∧ Real.sin (a n) = 1 / n

/-- 条件を満たす数列 a_n が存在する。 -/
theorem exists_isA : ∃ a, IsA a := by
  sorry

/-- 問題文が証明なしで用いてよいとする事実：a_n → 0。 -/
theorem tendsto_a {a : ℕ → ℝ} (ha : IsA a) : Tendsto a atTop (𝓝 0) := by
  sorry

/-- (2) n a_n → 1。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsA a) : Tendsto (fun n : ℕ ↦ n * a n) atTop (𝓝 1) := by
  sorry

/-- (3) x ≥ 0 のとき sin x ≤ x - x³/6 + x⁵/120。 -/
theorem part3 (x : ℝ) (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  sorry

/-- b_n は x > 0 における方程式 x - sin x = 1/n の解（n は自然数）。 -/
def IsB (b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < b n ∧ b n - Real.sin (b n) = 1 / n

/-- 条件を満たす数列 b_n が存在する。 -/
theorem exists_isB : ∃ b, IsB b := by
  sorry

/-- 問題文が証明なしで用いてよいとする事実：b_n → 0。 -/
theorem tendsto_b {b : ℕ → ℝ} (hb : IsB b) : Tendsto b atTop (𝓝 0) := by
  sorry

/-- (4) n b_n³ → 6。 -/
theorem part4 {b : ℕ → ℝ} (hb : IsB b) : Tendsto (fun n : ℕ ↦ n * b n ^ 3) atTop (𝓝 6) := by
  sorry

end NyushiMath.Kyushu.Y2026.LateScience.Problem02
