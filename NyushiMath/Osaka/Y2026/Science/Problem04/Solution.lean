module

public import Mathlib

/-!
# 大阪大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Science.Problem04

open Filter Topology Real

/-- 関数 f(x) = e^{-x} cos x。 -/
noncomputable def f (x : ℝ) : ℝ := exp (-x) * cos x

/-- (1) 0 ≤ x ≤ π/2 のとき 1 - x ≤ f(x) ≤ 1。 -/
theorem part1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) : 1 - x ≤ f x ∧ f x ≤ 1 := by
  sorry

/-- (2) の I(a) = ∫_0^a (x + a) f(x)/(x² + a²) dx（問題文では 0 < a ≤ π/2 に対して定める）。 -/
noncomputable def I (a : ℝ) : ℝ := ∫ x in 0..a, (x + a) * f x / (x ^ 2 + a ^ 2)

/-- (2) a → +0 のとき I(a) → π/4 + (1/2) log 2。 -/
theorem part2 : Tendsto I (𝓝[>] 0) (𝓝 (π / 4 + 1 / 2 * log 2)) := by
  sorry

end NyushiMath.Osaka.Y2026.Science.Problem04
