module

public import Mathlib

/-!
# 東北大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem05

open MeasureTheory Set Real

/-- 曲線 C の x 座標 x = eᵗ cos t。 -/
noncomputable def xC (t : ℝ) : ℝ := exp t * cos t

/-- 曲線 C の y 座標 y = eᵗ sin t。 -/
noncomputable def yC (t : ℝ) : ℝ := exp t * sin t

/-- 曲線 C：点 (eᵗ cos t, eᵗ sin t)（0 ≤ t ≤ π/2）全体。 -/
noncomputable def curve : Set (ℝ × ℝ) := (fun t ↦ (xC t, yC t)) '' Icc 0 (π / 2)

/-- C の媒介変数 t に対応する点における接線：点 (x(t), y(t)) を通り，方向ベクトルが
(x'(t), y'(t)) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | deriv yC t * (X.1 - xC t) = deriv xC t * (X.2 - yC t)}

/-- 直線 L は y 軸と平行：L は x = c の形の直線。 -/
def IsVertical (L : Set (ℝ × ℝ)) : Prop := ∃ c, L = {X | X.1 = c}

/-- ℓ の条件：ℓ は曲線 C の y 軸に平行な接線。 -/
def IsVerticalTangent (ℓ : Set (ℝ × ℝ)) : Prop :=
  IsVertical ℓ ∧ ∃ t ∈ Icc 0 (π / 2), tangent t = ℓ

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {X | X.2 = 0}

/-- 曲線 C，直線 ℓ および x 軸で囲まれる図形 D：C，ℓ，x 軸のいずれの上にもない点のうち，
これらを横切らずに行ける範囲（C，ℓ，x 軸の和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（体積は変わらない）。 -/
def D (ℓ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p ∉ curve ∪ ℓ ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ ℓ ∪ xAxis)ᶜ p)}

/-- D を x 軸の周りに1回転させてできる立体：D の点 (x, y) を x 軸の周りに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid (ℓ : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D ℓ, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- (1) 直線 ℓ の方程式は x = (√2/2) e^{π/4}。 -/
theorem part1 (ℓ : Set (ℝ × ℝ)) :
    IsVerticalTangent ℓ ↔ ℓ = {X | X.1 = √2 / 2 * exp (π / 4)} := by
  sorry

/-- (2) I = ∫ e^{αt} cos βt dt = e^{αt}(α cos βt + β sin βt)/(α² + β²) + C，
J = ∫ e^{αt} sin βt dt = e^{αt}(α sin βt - β cos βt)/(α² + β²) + C（C は積分定数）。 -/
theorem part2 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (I J : ℝ → ℝ) :
    ((∀ t, HasDerivAt I (exp (α * t) * cos (β * t)) t) ↔
      ∃ C, ∀ t, I t =
        exp (α * t) * (α * cos (β * t) + β * sin (β * t)) / (α ^ 2 + β ^ 2) + C) ∧
    ((∀ t, HasDerivAt J (exp (α * t) * sin (β * t)) t) ↔
      ∃ C, ∀ t, J t =
        exp (α * t) * (α * sin (β * t) - β * cos (β * t)) / (α ^ 2 + β ^ 2) + C) := by
  sorry

/-- (3) D を x 軸の周りに1回転させてできる立体の体積は V = (√2 e^{3π/4} - 4)π/60。 -/
theorem part3 (ℓ : Set (ℝ × ℝ)) (hℓ : IsVerticalTangent ℓ) :
    (volume (solid ℓ)).toReal = (√2 * exp (3 * π / 4) - 4) * π / 60 := by
  sorry

end NyushiMath.Tohoku.Y2026.Science.Problem05
