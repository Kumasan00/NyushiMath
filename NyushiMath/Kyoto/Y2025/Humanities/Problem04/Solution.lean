module

public import Mathlib

/-!
# 京都大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem04

open MeasureTheory

/-- 曲線 C₁ の式 y = x² - 2|x|。 -/
def f₁ (x : ℝ) : ℝ := x ^ 2 - 2 * |x|

/-- 曲線 C₁: y = x² - 2|x|。 -/
def C₁ : Set (ℝ × ℝ) := {X | X.2 = f₁ X.1}

/-- 曲線 C₂ の式 y = x² - 5x + 7/4。 -/
noncomputable def f₂ (x : ℝ) : ℝ := x ^ 2 - 5 * x + 7 / 4

/-- 直線 l₁: x = 3/2。 -/
def l₁ : Set (ℝ × ℝ) := {X | X.1 = 3 / 2}

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (f : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 l₂ の条件：点 (0, 0) と異なる点 (a, f₁(a)) で C₁ と接し，さらに C₂ とも接する。 -/
def IsL₂ (l : Set (ℝ × ℝ)) : Prop :=
  (∃ a, (a, f₁ a) ≠ (0, 0) ∧ l = tangent f₁ a) ∧ ∃ b, l = tangent f₂ b

/-- 曲線 C₁ の α ≤ x ≤ 3/2 の部分，線分 PQ，線分 QR で囲まれる図形：α ≤ x ≤ 3/2 の範囲で，
線分 PQ より上（PQ 上を含む）で C₁ より下（C₁ 上を含む）にある点全体。「PQ より上」は，
真下（x 座標が同じ）に PQ 上の点があること。 -/
def region (α : ℝ) (P Q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X | α ≤ X.1 ∧ X.1 ≤ 3 / 2 ∧ (∃ Y ∈ segment ℝ P Q, Y.1 = X.1 ∧ Y.2 ≤ X.2) ∧ X.2 ≤ f₁ X.1}

/-- 図形の面積。 -/
noncomputable def area (α : ℝ) (P Q : ℝ × ℝ) : ℝ := (volume (region α P Q)).toReal

/-- (1) 点 (0, 0) と異なる点で C₁ と接し，さらに C₂ とも接する直線 l₂ はただ一つ存在する。 -/
theorem part1 : ∃! l : Set (ℝ × ℝ), IsL₂ l := by
  sorry

/-- (2) (1) の直線 l₂ について，C₁ と l₂ の共有点を P，その x 座標を α，l₁ と l₂ の共有点を Q，
C₁ と l₁ の共有点を R とすると，図形の面積は 9/2 である。 -/
theorem part2 (l₂ : Set (ℝ × ℝ)) (hl₂ : IsL₂ l₂) (P : ℝ × ℝ) (α : ℝ) (Q R : ℝ × ℝ)
    (hP : P ∈ C₁ ∩ l₂) (hα : P.1 = α) (hQ : Q ∈ l₁ ∩ l₂) (hR : R ∈ C₁ ∩ l₁) :
    area α P Q = 9 / 2 := by
  sorry

end NyushiMath.Kyoto.Y2025.Humanities.Problem04
