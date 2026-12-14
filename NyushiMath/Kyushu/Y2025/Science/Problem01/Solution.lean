module

public import Mathlib

/-!
# 九州大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Science.Problem01

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := 0

/-- 点 A(1, 1, -5)，B(-1, -1, 7)，C(1, -1, 3)。 -/
def A : Space := !₂[1, 1, -5]
@[inherit_doc A] def B : Space := !₂[-1, -1, 7]
@[inherit_doc A] def C : Space := !₂[1, -1, 3]

/-- 平面 α：3 点 A，B，C を通る平面。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 点 P を通り α に垂直な直線：P を通り，方向が α の方向の直交補空間であるもの。 -/
noncomputable def perpLine (P : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' P α.directionᗮ

/-- xy 平面：z 座標が 0 の点全体。 -/
def xyPlane : Set Space := {X | X 2 = 0}

/-- 点 Q は，点 P を通り α に垂直な直線と xy 平面との交点。 -/
def IsQ (P Q : Space) : Prop := Q ∈ perpLine P ∧ Q ∈ xyPlane

/-- (2) の対象：点 P(a, b, t) について，t がすべての実数値をとって変化するときの OQ の値全体。 -/
def oqValues (a b : ℝ) : Set ℝ := {d | ∃ t Q, IsQ !₂[a, b, t] Q ∧ dist O Q = d}

/-- A，B，C は同一直線上になく，α は平面である。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  sorry

/-- (1) 点 P(a, b, t) に対し，Q の座標は (a - 2t, b - 4t, 0)。 -/
theorem part1 (a b t : ℝ) (Q : Space) :
    IsQ !₂[a, b, t] Q ↔ Q = !₂[a - 2 * t, b - 4 * t, 0] := by
  sorry

/-- t が変化するときの OQ には最小値がある。 -/
theorem exists_isLeast_oqValues (a b : ℝ) : ∃ m, IsLeast (oqValues a b) m := by
  sorry

/-- (2) t がすべての実数値をとって変化するときの OQ の最小値が 1 以下となる条件は
-√5 ≤ 2a - b ≤ √5。 -/
theorem part2 (a b : ℝ) :
    (∃ m, IsLeast (oqValues a b) m ∧ m ≤ 1) ↔ -√5 ≤ 2 * a - b ∧ 2 * a - b ≤ √5 := by
  sorry

end NyushiMath.Kyushu.Y2025.Science.Problem01
