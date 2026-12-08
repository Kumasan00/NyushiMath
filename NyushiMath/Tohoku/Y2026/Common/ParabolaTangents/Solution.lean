module

public import Mathlib

/-!
# 放物線の接線と接点の垂直二等分線（東北大学 2026年度入試 理系・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Common/ParabolaTangents/README.md)

C の接線は接点の x 座標で表す（x = t における接線 `tangent t`）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Common.ParabolaTangents

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 C: y = x²。 -/
def C (x : ℝ) : ℝ := x ^ 2

/-- C の x = t における接線：点 (t, t²) を通り，傾きが微分係数の直線。 -/
noncomputable def tangent (t : ℝ) : Set Plane := {X | X 1 = deriv C t * (X 0 - t) + C t}

/-- 点 (u, u - 1)。 -/
noncomputable def A (u : ℝ) : Plane := !₂[u, u - 1]

/-- (2) の条件：ℓ₁ = (x = t₁ における接線)，ℓ₂ = (x = t₂ における接線) は相異なり，ともに
点 (u, u - 1) を通り，P₁, P₂ はそれぞれ C と ℓ₁, ℓ₂ の接点。 -/
def Cond (u : ℝ) (P₁ P₂ : Plane) : Prop :=
  ∃ t₁ t₂, tangent t₁ ≠ tangent t₂ ∧ A u ∈ tangent t₁ ∧ A u ∈ tangent t₂ ∧
    P₁ = !₂[t₁, C t₁] ∧ P₂ = !₂[t₂, C t₂]

/-- 線分 P₁P₂ の垂直二等分線 m。 -/
noncomputable def m (P₁ P₂ : Plane) : Set Plane := AffineSubspace.perpBisector P₁ P₂

/-- y 軸。 -/
def yAxis : Set Plane := {X | X 0 = 0}

/-- 直線 m と y 軸の交点の y 座標が q：u に対する (2) の P₁, P₂ について，m と y 軸の交点で
y 座標が q のものがある。 -/
def IsQ (u q : ℝ) : Prop := ∃ P₁ P₂, Cond u P₁ P₂ ∧ ∃ X ∈ m P₁ P₂ ∩ yAxis, X 1 = q

/-- (2) の対象：u が正の実数全体を動くときの q(u) の値全体。 -/
def qValues : Set ℝ := {q | ∃ u, 0 < u ∧ IsQ u q}

/-- (2) の対象：q(u) の最小値を与える u。 -/
def IsMinimizer (u : ℝ) : Prop := 0 < u ∧ ∃ q, IsQ u q ∧ IsLeast qValues q

/-- (1) u > 0 のとき，C の接線で点 (u, u - 1) を通るものはちょうど 2 本ある。 -/
theorem part1 (u : ℝ) (hu : 0 < u) :
    {ℓ : Set Plane | (∃ t, ℓ = tangent t) ∧ A u ∈ ℓ}.encard = 2 := by
  sorry

/-- (2) m は y 軸とただ 1 点で交わり，q(u) の最小値は 11/8，それを与える u の値は 1/4。 -/
theorem part2 :
    (∀ u, 0 < u → ∀ P₁ P₂, Cond u P₁ P₂ → ∃ X, m P₁ P₂ ∩ yAxis = {X}) ∧
      IsLeast qValues (11 / 8) ∧ ∀ u, IsMinimizer u ↔ u = 1 / 4 := by
  sorry

end NyushiMath.Tohoku.Y2026.Common.ParabolaTangents
