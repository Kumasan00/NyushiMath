module

public import Mathlib

/-!
# 神戸大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem02

/-- aₙ = √(n² + 1) - n。 -/
noncomputable def a (n : ℕ) : ℝ := √((n : ℝ) ^ 2 + 1) - n

/-- bₙ は 3n - 1/aₙ の小数部分（`Int.fract x = x - ⌊x⌋`，⌊x⌋ は x を超えない最大の整数）。 -/
noncomputable def b (n : ℕ) : ℝ := Int.fract (3 * n - 1 / a n)

/-- (1) 自然数 n について 0 < aₙ < 1。 -/
theorem part1 (n : ℕ) (hn : 0 < n) : 0 < a n ∧ a n < 1 := by
  sorry

/-- (2) 自然数 n について bₙ = n + 1 - √(n² + 1)。 -/
theorem part2 (n : ℕ) (hn : 0 < n) : b n = n + 1 - √((n : ℝ) ^ 2 + 1) := by
  sorry

/-- (3) 異なる自然数 m，n について aₘ + bₙ ≠ 1。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : a m + b n ≠ 1 := by
  sorry

end NyushiMath.Kobe.Y2025.Science.Problem02
