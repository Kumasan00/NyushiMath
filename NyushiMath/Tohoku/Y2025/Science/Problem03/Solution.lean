module

public import Mathlib

/-!
# 東北大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem03

open Set

/-- 関数 f(x) = x⁴ + (4a/3)x³ + (a + 2)x²。 -/
noncomputable def f (a x : ℝ) : ℝ := x ^ 4 + 4 * a / 3 * x ^ 3 + (a + 2) * x ^ 2

/-- (1) f(x) が極大値をもつような a の範囲は a < -2，-2 < a < 1 - √5，1 + √5 < a。 -/
theorem part1 (a : ℝ) :
    (∃ x₀, IsLocalMax (f a) x₀) ↔ a ∈ Iio (-2) ∪ Ioo (-2) (1 - √5) ∪ Ioi (1 + √5) := by
  sorry

/-- (2) f(x) が x = 0 で極大値をもつような a の範囲は a < -2。 -/
theorem part2 (a : ℝ) : IsLocalMax (f a) 0 ↔ a ∈ Iio (-2) := by
  sorry

end NyushiMath.Tohoku.Y2025.Science.Problem03
