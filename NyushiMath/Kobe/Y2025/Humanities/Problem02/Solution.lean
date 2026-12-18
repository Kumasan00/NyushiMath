module

public import Mathlib

/-!
# 神戸大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Humanities.Problem02

/-- aₙ = √(n² + 1)。 -/
noncomputable def a (n : ℕ) : ℝ := √((n : ℝ) ^ 2 + 1)

/-- bₙ は aₙ の小数部分（`Int.fract x = x - ⌊x⌋`，⌊x⌋ は x を超えない最大の整数）。 -/
noncomputable def b (n : ℕ) : ℝ := Int.fract (a n)

/-- (1) 自然数 n について aₙ < n + 1。 -/
theorem part1 (n : ℕ) (hn : 0 < n) : a n < n + 1 := by
  sorry

/-- (2) 自然数 n について bₙ = √(n² + 1) - n。 -/
theorem part2 (n : ℕ) (hn : 0 < n) : b n = √((n : ℝ) ^ 2 + 1) - n := by
  sorry

/-- (3) 異なる自然数 m，n について bₘ ≠ bₙ。 -/
theorem part3 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) : b m ≠ b n := by
  sorry

end NyushiMath.Kobe.Y2025.Humanities.Problem02
