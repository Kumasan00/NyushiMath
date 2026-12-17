module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第7問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem07/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem07

open Filter Topology Real

/-- 関数 f(x) = (16 - x²)/√(x⁴ - 2x² + 16)（根号の中は (x² - 1)² + 15 > 0）。 -/
noncomputable def f (x : ℝ) : ℝ := (16 - x ^ 2) / √(x ^ 4 - 2 * x ^ 2 + 16)

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 曲線 y = f(x) の x = a における接線：点 (a, f(a)) を通り，傾きが微分係数 f'(a) の直線。 -/
noncomputable def tangent (a : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f a * (X.1 - a) + f a}

/-- f はすべての実数で微分可能（`deriv f` は f' そのもの）。 -/
theorem differentiable_f : Differentiable ℝ f := by
  sorry

/-- f' もすべての実数で微分可能（`deriv^[2] f` は f'' そのもの）。 -/
theorem differentiable_deriv_f : Differentiable ℝ (deriv f) := by
  sorry

/-- (1) f'(x) = 0 を満たす実数 x は x = 0 のみ。 -/
theorem part1 : {x | deriv f x = 0} = {0} := by
  sorry

/-- (2) f''(x) = 0 を満たす実数 x は x = 0, ±2。 -/
theorem part2 : {x | deriv^[2] f x = 0} = {-2, 0, 2} := by
  sorry

/-- (3) y = f(x) のグラフは y 軸対称で，x ≤ 0 で増加，x ≥ 0 で減少し，最高点は (0, 4)，
x 軸との交点は (±4, 0)。|x| < 2 で上に凸，x < -2，x > 2 で下に凸であり，変曲点は (±2, √6) の
2点。x → ±∞ で f(x) → -1（漸近線 y = -1）で，グラフは y = -1 より上にある。 -/
theorem part3 :
    (∀ x, f (-x) = f x) ∧
      StrictMonoOn f (Set.Iic 0) ∧ StrictAntiOn f (Set.Ici 0) ∧
      IsGreatest (Set.range f) 4 ∧ f 0 = 4 ∧ {x | f x = 0} = {-4, 4} ∧
      StrictConvexOn ℝ (Set.Iio (-2)) f ∧ StrictConcaveOn ℝ (Set.Ioo (-2) 2) f ∧
      StrictConvexOn ℝ (Set.Ioi 2) f ∧
      {Q | IsInflectionPoint f Q} = {(-2, √6), (2, √6)} ∧
      Tendsto f atTop (𝓝 (-1)) ∧ Tendsto f atBot (𝓝 (-1)) ∧ (∀ x, -1 < f x) := by
  sorry

/-- (4) 点 (0, t) から曲線 y = f(x) に接線が引けるような t の範囲は -1 < t ≤ 8√6/3。 -/
theorem part4 (t : ℝ) :
    (∃ a, ((0 : ℝ), t) ∈ tangent a) ↔ t ∈ Set.Ioc (-1) (8 * √6 / 3) := by
  sorry

end NyushiMath.Chiba.Y2025.General.Problem07
