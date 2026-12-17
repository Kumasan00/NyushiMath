module

public import Mathlib

/-!
# 北海道大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.LateScience.Problem02

/-- (1) 0.3 < log₁₀ 2 が成り立つ。 -/
theorem part1 : (0.3 : ℝ) < Real.logb 10 2 := by
  sorry

/-- (2) (1100)² < 2⁻³ · 10ⁿ を満たす最小の自然数 n は 7。 -/
theorem part2 : IsLeast {n : ℕ | 0 < n ∧ (1100 : ℝ) ^ 2 < 2 ^ (-3 : ℤ) * 10 ^ n} 7 := by
  sorry

/-- (3) log₁₀ 2 < 0.305 が成り立つ。 -/
theorem part3 : Real.logb 10 2 < (0.305 : ℝ) := by
  sorry

end NyushiMath.Hokkaido.Y2026.LateScience.Problem02
