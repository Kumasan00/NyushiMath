module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateScience.Problem02

open Complex ComplexConjugate

/-- 複素数 z = 4t + (t² - 4)i。 -/
noncomputable def z (t : ℝ) : ℂ := 4 * t + (t ^ 2 - 4) * I

/-- 複素数 w = 2z̄/(|z| - 2) - i。 -/
noncomputable def w (t : ℝ) : ℂ := 2 * conj (z t) / ((‖z t‖ - 2 : ℝ) : ℂ) - I

/-- w の実部 x。 -/
noncomputable def x (t : ℝ) : ℝ := (w t).re

/-- w の虚部 y。 -/
noncomputable def y (t : ℝ) : ℝ := (w t).im

/-- (5) の対象：t が実数全体を動くとき，複素数平面上で点 w が描く図形 C。 -/
noncomputable def C : Set ℂ := Set.range w

/-- (1) |z| = t² + 4 であり，|z| - 2 ≥ 2。 -/
theorem part1 (t : ℝ) : ‖z t‖ = t ^ 2 + 4 ∧ 2 ≤ ‖z t‖ - 2 := by
  sorry

/-- (2) x = 8t/(t² + 2)，y + 3 = 12/(t² + 2)。 -/
theorem part2 (t : ℝ) : x t = 8 * t / (t ^ 2 + 2) ∧ y t + 3 = 12 / (t ^ 2 + 2) := by
  sorry

/-- (3) t = 3x/(2(y + 3))。 -/
theorem part3 (t : ℝ) : t = 3 * x t / (2 * (y t + 3)) := by
  sorry

/-- (4) t が実数全体を動くとき，点 (x, y) は楕円 E：x²/8 + y²/9 = 1 上を動く。 -/
theorem part4 (t : ℝ) : (x t, y t) ∈ {p : ℝ × ℝ | p.1 ^ 2 / 8 + p.2 ^ 2 / 9 = 1} := by
  sorry

/-- (5) 図形 C は，楕円 (Re w)²/8 + (Im w)²/9 = 1 から点 -3i を除いたもの。 -/
theorem part5 : C = {v : ℂ | v.re ^ 2 / 8 + v.im ^ 2 / 9 = 1} \ {-3 * I} := by
  sorry

end NyushiMath.UEC.Y2026.LateScience.Problem02
