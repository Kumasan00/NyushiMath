module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Science.Problem01

open Filter Topology Real

/-- 関数 f(x) = cos x/(2 + sin x)（0 < x < 2π で考える。分母は 2 + sin x ≥ 1 > 0）。 -/
noncomputable def f (x : ℝ) : ℝ := cos x / (2 + sin x)

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- (1) 0 < x < 2π で，f は 0 < x < 7π/6 で減少，7π/6 < x < 11π/6 で増加，11π/6 < x < 2π で
減少し，極小となるのは x = 7π/6 だけで極小値は -√3/3，極大となるのは x = 11π/6 だけで極大値は
√3/3。C は 0 < x < π/2 と 3π/2 < x < 2π で上に凸，π/2 < x < 3π/2 で下に凸で，変曲点は
(π/2, 0)，(3π/2, 0) の 2 点。x → +0，x → 2π - 0 で f(x) → 1/2。 -/
theorem part1 :
    StrictAntiOn f (Set.Ioo 0 (7 * π / 6)) ∧
      StrictMonoOn f (Set.Ioo (7 * π / 6) (11 * π / 6)) ∧
      StrictAntiOn f (Set.Ioo (11 * π / 6) (2 * π)) ∧
      {x ∈ Set.Ioo 0 (2 * π) | IsLocalMin f x} = {7 * π / 6} ∧ f (7 * π / 6) = -(√3 / 3) ∧
      {x ∈ Set.Ioo 0 (2 * π) | IsLocalMax f x} = {11 * π / 6} ∧ f (11 * π / 6) = √3 / 3 ∧
      StrictConcaveOn ℝ (Set.Ioo 0 (π / 2)) f ∧
      StrictConvexOn ℝ (Set.Ioo (π / 2) (3 * π / 2)) f ∧
      StrictConcaveOn ℝ (Set.Ioo (3 * π / 2) (2 * π)) f ∧
      {Q | Q.1 ∈ Set.Ioo 0 (2 * π) ∧ IsInflectionPoint f Q} = {(π / 2, 0), (3 * π / 2, 0)} ∧
      Tendsto f (𝓝[>] 0) (𝓝 (1 / 2)) ∧ Tendsto f (𝓝[<] (2 * π)) (𝓝 (1 / 2)) := by
  sorry

/-- (2) t → ∞ のとき ∫₁ᵗ log((x + 1)/x) dx - log t → 1 - 2 log 2。 -/
theorem part2 :
    Tendsto (fun t : ℝ ↦ (∫ x in 1..t, log ((x + 1) / x)) - log t) atTop
      (𝓝 (1 - 2 * log 2)) := by
  sorry

end NyushiMath.YNU.Y2025.Science.Problem01
