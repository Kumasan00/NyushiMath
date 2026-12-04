module

public import Mathlib

/-!
# 大阪大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Science.Problem04

open Filter Topology Real

/-- (1) t > 0 のとき -1/t < ∫_t^{2t} (sin x)/x² dx < 1/t。 -/
theorem part1 (t : ℝ) (ht : 0 < t) :
    -1 / t < ∫ x in t..2 * t, sin x / x ^ 2 ∧ ∫ x in t..2 * t, sin x / x ^ 2 < 1 / t := by
  sorry

/-- (2) t → ∞ のとき ∫_t^{2t} (cos x)/x dx → 0。 -/
theorem part2 : Tendsto (fun t : ℝ ↦ ∫ x in t..2 * t, cos x / x) atTop (𝓝 0) := by
  sorry

/-- (3) の関数 f(x) = sin(3x/2) sin(x/2)。 -/
noncomputable def f (x : ℝ) : ℝ := sin (3 * x / 2) * sin (x / 2)

/-- (3) t → ∞ のとき ∫_1^t f(x)/x dx → (1/2) ∫_1^2 (cos x)/x dx。 -/
theorem part3 :
    Tendsto (fun t : ℝ ↦ ∫ x in (1 : ℝ)..t, f x / x) atTop
      (𝓝 (1 / 2 * ∫ x in (1 : ℝ)..2, cos x / x)) := by
  sorry

end NyushiMath.Osaka.Y2025.Science.Problem04
