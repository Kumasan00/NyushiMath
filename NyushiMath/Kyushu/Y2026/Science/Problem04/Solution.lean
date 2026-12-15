module

public import Mathlib

/-!
# 九州大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Science.Problem04

/-- (1) √2 + √3 = √(5 + 2√6) であり，√2 + √3 は無理数である。 -/
theorem part1 : √2 + √3 = √(5 + 2 * √6) ∧ Irrational (√2 + √3) := by
  sorry

/-- (2) 係数がすべて有理数の 4 次方程式 x⁴ - 10x² + 1 = 0 は √2 + √3 を解にもち，その解の全体は
√2 + √3，√2 - √3，-√2 + √3，-√2 - √3 である。 -/
theorem part2 :
    (√2 + √3) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 ∧
      {z : ℂ | z ^ 4 - 10 * z ^ 2 + 1 = 0} =
        {((√2 + √3 : ℝ) : ℂ), ((√2 - √3 : ℝ) : ℂ), ((-√2 + √3 : ℝ) : ℂ),
          ((-√2 - √3 : ℝ) : ℂ)} := by
  sorry

/-- (3) √2 + √3 を解にもち，係数がすべて有理数の 2 次方程式 ax² + bx + c = 0（a ≠ 0）は存在しない。 -/
theorem part3 :
    ¬∃ a b c : ℚ, a ≠ 0 ∧ (a : ℝ) * (√2 + √3) ^ 2 + b * (√2 + √3) + c = 0 := by
  sorry

end NyushiMath.Kyushu.Y2026.Science.Problem04
