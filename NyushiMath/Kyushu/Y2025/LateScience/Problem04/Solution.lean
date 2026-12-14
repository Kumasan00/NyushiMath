module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem04

open MeasureTheory Set Filter Topology Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C の x 座標 x = -cos θ - θ sin θ。 -/
noncomputable def xC (θ : ℝ) : ℝ := -cos θ - θ * sin θ

/-- 曲線 C の y 座標 y = sin θ - θ cos θ。 -/
noncomputable def yC (θ : ℝ) : ℝ := sin θ - θ * cos θ

/-- 媒介変数 θ に対応する曲線 C 上の点 (x(θ), y(θ))。 -/
noncomputable def P (θ : ℝ) : Plane := !₂[xC θ, yC θ]

/-- 曲線 C：点 (x(θ), y(θ))（0 ≤ θ ≤ π）全体。 -/
noncomputable def curve : Set Plane := P '' Icc 0 π

/-- C の媒介変数 θ に対応する点における接線：点 (x(θ), y(θ)) を通り，方向ベクトルが
(x'(θ), y'(θ)) の直線。x'(θ) = y'(θ) = 0 となる θ では平面全体になり，直線ではない。 -/
noncomputable def tangent (θ : ℝ) : Set Plane :=
  {X | deriv yC θ * (X 0 - xC θ) = deriv xC θ * (X 1 - yC θ)}

/-- 直線 L は y 軸と平行：L は x = c の形の直線。 -/
def IsVertical (L : Set Plane) : Prop := ∃ c, L = {X | X 0 = c}

/-- (1) dx/dθ = -θ cos θ，dy/dθ = θ sin θ。x は 0 ≤ θ ≤ π/2 で減少，π/2 ≤ θ ≤ π で増加し，
θ = π/2 で極小値 -π/2 をとり，極大値はない。y は 0 ≤ θ ≤ π で増加し，極値をもたない。
C は (-1, 0) から (1, π) に至り，y 軸に平行な直線と接するときの接点は (-π/2, 1)。
両端の接線は水平（θ = 0 では x'(θ) = y'(θ) = 0 なので，接線の傾き y'(θ)/x'(θ) が
θ → +0 で 0 に収束することで表す）。 -/
theorem part1 :
    (∀ θ, HasDerivAt xC (-θ * cos θ) θ ∧ HasDerivAt yC (θ * sin θ) θ) ∧
      StrictAntiOn xC (Icc 0 (π / 2)) ∧ StrictMonoOn xC (Icc (π / 2) π) ∧
      IsLocalMin xC (π / 2) ∧ xC (π / 2) = -(π / 2) ∧ (∀ θ ∈ Ioo 0 π, ¬IsLocalMax xC θ) ∧
      StrictMonoOn yC (Icc 0 π) ∧ (∀ θ ∈ Ioo 0 π, ¬IsLocalMin yC θ ∧ ¬IsLocalMax yC θ) ∧
      P 0 = !₂[-1, 0] ∧ P π = !₂[1, π] ∧
      {Q | ∃ θ ∈ Icc 0 π, IsVertical (tangent θ) ∧ Q = P θ} = {!₂[-(π / 2), 1]} ∧
      Tendsto (fun θ ↦ deriv yC θ / deriv xC θ) (𝓝[>] 0) (𝓝 0) ∧
      tangent π = {X | X 1 = π} := by
  sorry

/-- θ₁ の条件：θ = 0 の位置から C 上を動く点 P が θ に対応する点に来たときの軌跡の長さ
（0 ≤ θ' ≤ θ で P が描く曲線の全変動。内接する折れ線の長さの上限）が 2π²/9 である。 -/
def IsTheta1 (θ : ℝ) : Prop :=
  θ ∈ Icc 0 π ∧ eVariationOn P (Icc 0 θ) = ENNReal.ofReal (2 * π ^ 2 / 9)

/-- (2) θ₁ = 2π/3。 -/
theorem part2 (θ : ℝ) : IsTheta1 θ ↔ θ = 2 * π / 3 := by
  sorry

/-- 軌跡の長さが 2π²/9 に達する θ₁ が存在する。 -/
theorem exists_isTheta1 : ∃ θ, IsTheta1 θ := by
  sorry

/-- x 軸。 -/
def xAxis : Set Plane := {X | X 1 = 0}

/-- y 軸。 -/
def yAxis : Set Plane := {X | X 0 = 0}

/-- H は点 A から y 軸に引いた垂線の足：H は y 軸上にあり，AH は y 軸（方向ベクトル (0, 1)）に
垂直。 -/
def IsFoot (A H : Plane) : Prop := H ∈ yAxis ∧ inner ℝ (H - A) (!₂[0, 1] : Plane) = 0

/-- 任意の点から y 軸に垂線の足がとれる。 -/
theorem exists_isFoot (A : Plane) : ∃ H, IsFoot A H := by
  sorry

/-- 垂線：P₁ と垂線の足 H を結ぶ線分。 -/
noncomputable def perp (θ₁ : ℝ) (H : Plane) : Set Plane := segment ℝ (P θ₁) H

/-- 境界：垂線，曲線 C，x 軸，y 軸の和集合。 -/
noncomputable def boundary (θ₁ : ℝ) (H : Plane) : Set Plane := perp θ₁ H ∪ curve ∪ xAxis ∪ yAxis

/-- 垂線，曲線 C，x 軸，y 軸で囲まれる図形：境界上にない点のうち，属する境界の補集合の連結成分が
有界であり，その連結成分の境界（`frontier`）が垂線，C，x 軸，y 軸の4つすべてと共有点をもつもの
全体（4つのうちの一部だけで囲まれる部分は除く）。境界は含めない（面積は変わらない）。 -/
def region (θ₁ : ℝ) (H : Plane) : Set Plane :=
  {p | p ∉ boundary θ₁ H ∧ Bornology.IsBounded (connectedComponentIn (boundary θ₁ H)ᶜ p) ∧
    ∀ T ∈ ({perp θ₁ H, curve, xAxis, yAxis} : Set (Set Plane)),
      (frontier (connectedComponentIn (boundary θ₁ H)ᶜ p) ∩ T).Nonempty}

/-- 図形の面積。 -/
noncomputable def area (θ₁ : ℝ) (H : Plane) : ℝ := (volume (region θ₁ H)).toReal

/-- (3) 面積は 4π³/81 + √3π²/18 + π/6 - √3/8。 -/
theorem part3 (θ₁ : ℝ) (H : Plane) (hθ₁ : IsTheta1 θ₁) (hH : IsFoot (P θ₁) H) :
    area θ₁ H = 4 * π ^ 3 / 81 + √3 * π ^ 2 / 18 + π / 6 - √3 / 8 := by
  sorry

end NyushiMath.Kyushu.Y2025.LateScience.Problem04
