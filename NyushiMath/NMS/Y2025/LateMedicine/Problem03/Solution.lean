module

public import Mathlib

/-!
# 日本医科大学 2025年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.LateMedicine.Problem03

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C: x² + 2y² = 2（x > 0，y < 0）。 -/
def C : Set Plane := {X | X 0 ^ 2 + 2 * X 1 ^ 2 = 2 ∧ 0 < X 0 ∧ X 1 < 0}

/-- 点 P の x 座標 √2 cos θ。 -/
noncomputable def xC (θ : ℝ) : ℝ := √2 * cos θ

/-- 点 P の y 座標 -sin θ。 -/
noncomputable def yC (θ : ℝ) : ℝ := -sin θ

/-- 点 P(√2 cos θ, -sin θ)（0 < θ < π/2 で考える）。 -/
noncomputable def P (θ : ℝ) : Plane := !₂[xC θ, yC θ]

/-- 点 P における曲線 C の法線 L_θ：P を通り，P における C の接線（方向ベクトル (x'(θ), y'(θ))）に
垂直な直線。すなわち，ベクトル X - P が (x'(θ), y'(θ)) と直交する点 X 全体。 -/
noncomputable def L (θ : ℝ) : Set Plane :=
  {X | ⟪X - P θ, !₂[deriv xC θ, deriv yC θ]⟫_ℝ = 0}

/-- 連立不等式 0 ≤ x ≤ 1/4，0 ≤ y によって定まる領域 R。 -/
def R : Set Plane := {X | (0 ≤ X 0 ∧ X 0 ≤ 1 / 4) ∧ 0 ≤ X 1}

/-- 点 P が曲線 C 上を動く（θ が 0 < θ < π/2 の範囲を動く）とき，法線 L_θ と R の共通部分が
通過する領域 D。 -/
noncomputable def D : Set Plane := ⋃ θ ∈ Ioo 0 (π / 2), L θ ∩ R

/-- D の面積 S。 -/
noncomputable def S : ℝ := (volume D).toReal

/-- 問2 の関数 f(θ) = -k tan θ + sin θ（0 < θ < π/2 で考える）。 -/
noncomputable def f (k θ : ℝ) : ℝ := -k * tan θ + sin θ

/-- α は θ の方程式 f'(θ) = 0（0 < θ < π/2）の解である。 -/
def IsAlpha (k α : ℝ) : Prop := α ∈ Ioo 0 (π / 2) ∧ deriv (f k) α = 0

/-- β は θ の方程式 f(θ) = 0（0 < θ < π/2）の解である。 -/
def IsBeta (k β : ℝ) : Prop := β ∈ Ioo 0 (π / 2) ∧ f k β = 0

/-- 0 < θ < π/2 のとき点 P は C 上にあり，θ がこの範囲を動くと P は C 全体を動く。 -/
theorem image_P : P '' Ioo 0 (π / 2) = C := by
  sorry

/-- 0 < θ < π/2 で f は微分可能で，f'(θ) = -k/cos²θ + cos θ。 -/
theorem hasDerivAt_f (k : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    HasDerivAt (f k) (-k / cos θ ^ 2 + cos θ) θ := by
  sorry

/-- 0 < k < 1 のとき，方程式 f'(θ) = 0 の解 α がただ1つ存在する。 -/
theorem existsUnique_isAlpha {k : ℝ} (hk : k ∈ Ioo 0 1) : ∃! α, IsAlpha k α := by
  sorry

/-- 0 < k < 1 のとき，方程式 f(θ) = 0 の解 β がただ1つ存在する。 -/
theorem existsUnique_isBeta {k : ℝ} (hk : k ∈ Ioo 0 1) : ∃! β, IsBeta k β := by
  sorry

/-- 問1 法線 L_θ の方程式は y = -√2 tan θ x + sin θ：(ア) -√2 tan θ，(イ) sin θ。 -/
theorem part1 {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    L θ = {X | X 1 = -√2 * tan θ * X 0 + sin θ} := by
  sorry

/-- 問2 f(α) = (1 - k^(2/3))^(3/2)。y = f(θ) のグラフは，θ → +0 で 0 に近づき，0 < θ ≤ α で増加，
α ≤ θ < π/2 で減少し，α < β で，横軸との共有点は θ = β だけであり，θ → π/2 - 0 で -∞ に
発散する。 -/
theorem part2 {k α β : ℝ} (hk : k ∈ Ioo 0 1) (hα : IsAlpha k α) (hβ : IsBeta k β) :
    f k α = (1 - k ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ∧
      Tendsto (f k) (𝓝[>] 0) (𝓝 0) ∧
      StrictMonoOn (f k) (Ioc 0 α) ∧ StrictAntiOn (f k) (Ico α (π / 2)) ∧
      α < β ∧ {θ ∈ Ioo 0 (π / 2) | f k θ = 0} = {β} ∧
      Tendsto (f k) (𝓝[<] (π / 2)) atBot := by
  sorry

/-- 問3 D は，x = 0 では 0 < y < 1 の部分，0 < x ≤ 1/4 では直線 y = 0 から曲線
(√2 x)^(2/3) + y^(2/3) = 1 までの間（両端を含む）である。右端 x = 1/4 では 0 ≤ y ≤ √2/4 となる。 -/
theorem part3 :
    D = {X | (X 0 = 0 ∧ 0 < X 1 ∧ X 1 < 1) ∨
      ((0 < X 0 ∧ X 0 ≤ 1 / 4) ∧ 0 ≤ X 1 ∧
        (√2 * X 0) ^ (2 / 3 : ℝ) + X 1 ^ (2 / 3 : ℝ) ≤ 1)} ∧
      {t : ℝ | !₂[1 / 4, t] ∈ D} = Icc 0 (√2 / 4) := by
  sorry

/-- 問4 D の面積は S = (3√2/128)π + √2/32。 -/
theorem part4 : S = 3 * √2 / 128 * π + √2 / 32 := by
  sorry

end NyushiMath.NMS.Y2025.LateMedicine.Problem03
