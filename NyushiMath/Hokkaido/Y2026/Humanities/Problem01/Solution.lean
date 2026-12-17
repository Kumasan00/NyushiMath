module

public import Mathlib

/-!
# 北海道大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Humanities.Problem01

/-- 関数 f(x) = x³ - 2x²。 -/
def f (x : ℝ) : ℝ := x ^ 3 - 2 * x ^ 2

/-- (1) f の極大値は 0 だけ，極小値は -32/27 だけである。 -/
theorem part1 :
    f '' {x | IsLocalMax f x} = {0} ∧ f '' {x | IsLocalMin f x} = {-32 / 27} := by
  sorry

/-- (2) a > 2 のとき，0 ≤ x ≤ a における f(x) の最大値は a³ - 2a²。 -/
theorem part2 (a : ℝ) (ha : 2 < a) : IsGreatest (f '' Set.Icc 0 a) (a ^ 3 - 2 * a ^ 2) := by
  sorry

/-- (3) a > 2 のとき，∫₀^a |f(x)| dx = a⁴/4 - 2a³/3 + 8/3。 -/
theorem part3 (a : ℝ) (ha : 2 < a) :
    ∫ x in (0 : ℝ)..a, |f x| = a ^ 4 / 4 - 2 * a ^ 3 / 3 + 8 / 3 := by
  sorry

end NyushiMath.Hokkaido.Y2026.Humanities.Problem01
