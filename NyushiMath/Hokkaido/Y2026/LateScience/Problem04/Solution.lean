module

public import Mathlib

/-!
# 北海道大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.LateScience.Problem04

open Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 放物線 C₁: y = x² - 3x の式。 -/
def f (x : ℝ) : ℝ := x ^ 2 - 3 * x

/-- 円 C₂: x² + y² = r²。 -/
def C₂ (r : ℝ) : Set Plane := {X | X 0 ^ 2 + X 1 ^ 2 = r ^ 2}

/-- C₁ の点 (t, t² - 3t) における C₁ の接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set Plane := {X | X 1 = deriv f t * (X 0 - t) + f t}

/-- 直線 ℓ が C₁ と C₂ の両方に接する：ℓ は C₁ のある点における C₁ の接線で，C₂ との共有点が
ただ 1 つ。 -/
def IsCommonTangent (r : ℝ) (ℓ : Set Plane) : Prop :=
  (∃ t, ℓ = tangent t) ∧ (ℓ ∩ C₂ r).encard = 1

/-- (1) C₁ の点 (a, a² - 3a) における C₁ の接線は y = (2a - 3)x - a² で，この接線と原点の距離は
a²/√((2a - 3)² + 1)。 -/
theorem part1 (a : ℝ) :
    tangent a = {X | X 1 = (2 * a - 3) * X 0 - a ^ 2} ∧
      Metric.infDist O (tangent a) = a ^ 2 / √((2 * a - 3) ^ 2 + 1) := by
  sorry

/-- (2) C₁ と C₂ の両方に接する直線が 4 本存在する r の値の範囲は 5√5/4 < r < 2√2。 -/
theorem part2 (r : ℝ) (hr : 0 < r) :
    {ℓ | IsCommonTangent r ℓ}.encard = 4 ↔ r ∈ Set.Ioo (5 * √5 / 4) (2 * √2) := by
  sorry

end NyushiMath.Hokkaido.Y2026.LateScience.Problem04
