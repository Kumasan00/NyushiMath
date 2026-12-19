module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateHumanities.Problem04

open Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- x₁(t) = 2cos t - cos 2t。 -/
noncomputable def x₁ (t : ℝ) : ℝ := 2 * cos t - cos (2 * t)

/-- y₁(t) = 2sin t - sin 2t。 -/
noncomputable def y₁ (t : ℝ) : ℝ := 2 * sin t - sin (2 * t)

/-- x₂(t) = 3cos t - cos 3t。 -/
noncomputable def x₂ (t : ℝ) : ℝ := 3 * cos t - cos (3 * t)

/-- y₂(t) = 3sin t - sin 3t。 -/
noncomputable def y₂ (t : ℝ) : ℝ := 3 * sin t - sin (3 * t)

/-- (1) の点 (x₁(t), y₁(t))。 -/
noncomputable def P₁ (t : ℝ) : Plane := !₂[x₁ t, y₁ t]

/-- (1) の点 (x₂(t), y₂(t))。 -/
noncomputable def P₂ (t : ℝ) : Plane := !₂[x₂ t, y₂ t]

/-- (1) の f(t)：2点 (x₁(t), y₁(t)) と (x₂(t), y₂(t)) の距離。 -/
noncomputable def f (t : ℝ) : ℝ := dist (P₁ t) (P₂ t)

/-- (2) の g(t) = x₁(t)y₂(t) - x₂(t)y₁(t)。 -/
noncomputable def g (t : ℝ) : ℝ := x₁ t * y₂ t - x₂ t * y₁ t

/-- (1) 0 ≤ t ≤ π で，f(t) は t = π/2 のとき最大値 √5，t = 0, π のとき最小値 1 をとる。 -/
theorem part1 :
    IsGreatest (f '' Set.Icc 0 π) √5 ∧ {t ∈ Set.Icc 0 π | f t = √5} = {π / 2} ∧
      IsLeast (f '' Set.Icc 0 π) 1 ∧ {t ∈ Set.Icc 0 π | f t = 1} = {0, π} := by
  sorry

/-- (2) 0 ≤ t ≤ π で，g(t) は t = 2π/3 のとき最大値 3√3 をとる。 -/
theorem part2 :
    IsGreatest (g '' Set.Icc 0 π) (3 * √3) ∧ {t ∈ Set.Icc 0 π | g t = 3 * √3} = {2 * π / 3} := by
  sorry

end NyushiMath.YNU.Y2026.LateHumanities.Problem04
