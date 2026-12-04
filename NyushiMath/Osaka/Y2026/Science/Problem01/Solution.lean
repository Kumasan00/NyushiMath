module

public import Mathlib

/-!
# 大阪大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Science.Problem01

open MeasureTheory Real

/-- 曲線 C: y = x - x³。 -/
def curve (x : ℝ) : ℝ := x - x ^ 3

/-- C 上の点 (s, s - s³) における C の接線 ℓ_s：その点を通り，傾きが微分係数の直線。 -/
noncomputable def tangent (s : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv curve s * (X.1 - s) + curve s}

/-- ℓ₀ と ℓ₁ の交点 P（交点全体の集合）。 -/
noncomputable def P : Set (ℝ × ℝ) := tangent 0 ∩ tangent 1

/-- ℓ₀ と ℓ_t の交点 Q（交点全体の集合）。 -/
noncomputable def Q (t : ℝ) : Set (ℝ × ℝ) := tangent 0 ∩ tangent t

/-- ℓ₁ と ℓ_t の交点 R（交点全体の集合）。 -/
noncomputable def R (t : ℝ) : Set (ℝ × ℝ) := tangent 1 ∩ tangent t

/-- 三角形 PQR（P, Q, R の凸包）の面積 S(t)。 -/
noncomputable def S (t : ℝ) : ℝ := (volume (convexHull ℝ (P ∪ Q t ∪ R t))).toReal

/-- (1) 0 < t < 1 のとき，S(t) = 2t²(1 - t)/(3(1 + t))。 -/
theorem part1 (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    S t = 2 * t ^ 2 * (1 - t) / (3 * (1 + t)) := by
  sorry

/-- (2) の対象：0 < t < 1 の範囲で S(t) を最大にする t。 -/
def IsMaximizer (t : ℝ) : Prop := t ∈ Set.Ioo 0 1 ∧ IsGreatest (S '' Set.Ioo 0 1) (S t)

/-- (2) 0 < t < 1 における S(t) の最大値は (5√5 - 11)/3 で，最大にする t の値は (√5 - 1)/2。 -/
theorem part2 :
    IsGreatest (S '' Set.Ioo 0 1) ((5 * √5 - 11) / 3) ∧
      ∀ t, IsMaximizer t ↔ t = (√5 - 1) / 2 := by
  sorry

end NyushiMath.Osaka.Y2026.Science.Problem01
