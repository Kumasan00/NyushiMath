module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem01

/-- (1) 無理数 x = a + b√n について，x² + px + q = 0 をみたす有理数 p, q は
p = -2a, q = a² - b²n のただ一組である。 -/
theorem part1 (x : ℝ) (a b : ℚ) (n : ℕ) (hx : Irrational x) (_hn : 0 < n)
    (h : x = a + b * Real.sqrt n) (p q : ℚ) :
    x ^ 2 + p * x + q = 0 ↔ p = -2 * a ∧ q = a ^ 2 - b ^ 2 * n := by
  sorry

/-- (2) 無理数 x = a + b∛n について，x³ + px² + qx + r = 0 をみたす有理数 p, q, r は
p = -3a, q = 3a², r = -a³ - b³n のただ一組である。 -/
theorem part2 (x : ℝ) (a b : ℚ) (n : ℕ) (hx : Irrational x) (_hn : 0 < n)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) (p q r : ℚ) :
    x ^ 3 + p * x ^ 2 + q * x + r = 0 ↔
      p = -3 * a ∧ q = 3 * a ^ 2 ∧ r = -a ^ 3 - b ^ 3 * n := by
  sorry

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem01
