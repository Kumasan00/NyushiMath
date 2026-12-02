module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem01

open Real

/-- 問1 の z が動く範囲：絶対値が 2 である複素数全体。 -/
def D : Set ℂ := {z | ‖z‖ = 2}

/-- 問1 で最大値・最小値を求める量 |z - i/z|。 -/
noncomputable def f (z : ℂ) : ℝ := ‖z - Complex.I / z‖

/-- 問1 |z| = 2 のとき，|z - i/z| の最大値は 5/2，最小値は 3/2。 -/
theorem part1 : IsGreatest (f '' D) (5 / 2) ∧ IsLeast (f '' D) (3 / 2) := by
  sorry

/-- 問2 (1) ∫₀^√3 (x√(x² + 1) + 2x³ + 1)/(x² + 1) dx = 4 - 2 log 2 + π/3。 -/
theorem part2_1 :
    ∫ x in (0 : ℝ)..√3, (x * √(x ^ 2 + 1) + 2 * x ^ 3 + 1) / (x ^ 2 + 1) =
      4 - 2 * Real.log 2 + π / 3 := by
  sorry

/-- 問2 (2) ∫₀^{π/2} √((1 - cos x)/(1 + cos x)) dx = log 2。 -/
theorem part2_2 :
    ∫ x in (0 : ℝ)..π / 2, √((1 - cos x) / (1 + cos x)) = Real.log 2 := by
  sorry

end NyushiMath.Kyoto.Y2025.Science.Problem01
