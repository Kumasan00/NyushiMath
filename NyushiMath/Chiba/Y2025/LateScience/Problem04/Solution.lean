module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem04

/-- (3) の f(x) = 2x⁵ - x⁴ - 20x³ + ax² + bx + c（a，b，c は有理数。方程式の解は複素数の範囲で
考える）。 -/
def f (a b c : ℚ) (x : ℂ) : ℂ := 2 * x ^ 5 - x ^ 4 - 20 * x ^ 3 + a * x ^ 2 + b * x + c

/-- (1) 有理数 a，b について，a + b√2 = 0 ならば a = b = 0 である。 -/
theorem part1 (a b : ℚ) (h : (a : ℝ) + b * √2 = 0) : a = 0 ∧ b = 0 := by
  sorry

/-- (2) 有理数 a，b，c，d について，a + b√2 + c√3 + d√6 = 0 ならば a = b = c = d = 0 である。 -/
theorem part2 (a b c d : ℚ) (h : (a : ℝ) + b * √2 + c * √3 + d * √6 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  sorry

/-- (3) √2 - √3 が f(x) = 0 の解となるのは a = 10，b = 2，c = -1 のときに限り，そのとき
（前半の答えを代入）√2 - √3 と異なる解は 1/2，√2 + √3，-√2 - √3，-√2 + √3 である。 -/
theorem part3 :
    (∀ a b c : ℚ, f a b c ((√2 - √3 : ℝ) : ℂ) = 0 ↔ a = 10 ∧ b = 2 ∧ c = -1) ∧
      {z : ℂ | f 10 2 (-1) z = 0} \ {((√2 - √3 : ℝ) : ℂ)} =
        {(1 / 2 : ℂ), ((√2 + √3 : ℝ) : ℂ), ((-√2 - √3 : ℝ) : ℂ), ((-√2 + √3 : ℝ) : ℂ)} := by
  sorry

end NyushiMath.Chiba.Y2025.LateScience.Problem04
