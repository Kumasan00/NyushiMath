module

public import Mathlib

/-!
# 九州大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Humanities.Problem02

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := 0

/-- 点 A(1, 1, 1)，B(2, 2, 0)，C(4, 2, 2)。 -/
def A : Space := !₂[1, 1, 1]
@[inherit_doc A] def B : Space := !₂[2, 2, 0]
@[inherit_doc A] def C : Space := !₂[4, 2, 2]

/-- 球面 S: (x - 1)² + (y + 1)² + (z + 1)² = 1。 -/
def S : Set Space := {X | (X 0 - 1) ^ 2 + (X 1 + 1) ^ 2 + (X 2 + 1) ^ 2 = 1}

/-- 平面 α：3 点 A，B，C を通る平面。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 点 P の条件：P は S 上にあり，直線 OP は α と直交し，P の y 座標は -1 以下。 -/
def IsP (P : Space) : Prop :=
  P ∈ S ∧ line[ℝ, O, P].direction ⟂ α.direction ∧ P 1 ≤ -1

/-- 点 P から α に下ろした垂線：P を通り，方向が α の方向の直交補空間であるもの。 -/
noncomputable def perpLine (P : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' P α.directionᗮ

/-- 点 H は，P から α に下ろした垂線と α の交点。 -/
def IsH (P H : Space) : Prop := H ∈ perpLine P ∧ H ∈ α

/-- (1) P の座標は (1, -2, -1)。 -/
theorem part1 (P : Space) : IsP P ↔ P = !₂[1, -2, -1] := by
  sorry

/-- 条件をみたす点 P が存在する（(1) より P(1, -2, -1)）。 -/
theorem exists_isP : ∃ P, IsP P := ⟨_, (part1 _).2 rfl⟩

/-- P から α に下ろした垂線と α の交点 H が存在する。 -/
theorem exists_isH (P : Space) : ∃ H, IsH P H := by
  sorry

/-- (2) OH→ = OA→ + s AB→ + t AC→ をみたす実数 s，t は s = 1/6，t = -1/2。 -/
theorem part2 {P H : Space} (hP : IsP P) (hH : IsH P H) (s t : ℝ) :
    H -ᵥ O = (A -ᵥ O) + s • (B -ᵥ A) + t • (C -ᵥ A) ↔ s = 1 / 6 ∧ t = -1 / 2 := by
  sorry

/-- (3) 四面体 ABCP（4 点 A，B，C，P の凸包）の体積は 8/3。 -/
theorem part3 {P : Space} (hP : IsP P) :
    (volume (convexHull ℝ ({A, B, C, P} : Set Space))).toReal = 8 / 3 := by
  sorry

end NyushiMath.Kyushu.Y2026.Humanities.Problem02
