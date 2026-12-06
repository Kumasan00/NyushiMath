module

public import Mathlib

/-!
# 東北大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Humanities.Problem03

open MeasureTheory

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 四面体 OABC：4点 O, A, B, C は同一平面上にない。 -/
def IsTetrahedron (O A B C : Space) : Prop := ¬ Coplanar ℝ ({O, A, B, C} : Set Space)

/-- 点 D は AD→ = 3AB→ + 2AC→ を満たす。 -/
def IsD (A B C D : Space) : Prop := D -ᵥ A = (3 : ℝ) • (B -ᵥ A) + (2 : ℝ) • (C -ᵥ A)

/-- 問題の設定：四面体 OABC と点 D。 -/
def Setting (O A B C D : Space) : Prop := IsTetrahedron O A B C ∧ IsD A B C D

/-- 四面体 OABC の体積 V：4点 O, A, B, C の凸包の体積。 -/
noncomputable def tetraVolume (O A B C : Space) : ℝ :=
  (volume (convexHull ℝ ({O, A, B, C} : Set Space))).toReal

/-- 四角錐 OABDC の体積：5点 O, A, B, D, C の凸包の体積。 -/
noncomputable def pyramidVolume (O A B D C : Space) : ℝ :=
  (volume (convexHull ℝ ({O, A, B, D, C} : Set Space))).toReal

/-- P は線分 AD と線分 BC の交点。 -/
def IsP (A B C D P : Space) : Prop := P ∈ segment ℝ A D ∧ P ∈ segment ℝ B C

/-- 四面体 OABC は1辺の長さが1の正四面体（6辺の長さがすべて1）。 -/
def IsRegularTetrahedron (O A B C : Space) : Prop :=
  dist O A = 1 ∧ dist O B = 1 ∧ dist O C = 1 ∧ dist A B = 1 ∧ dist A C = 1 ∧ dist B C = 1

/-- (1) 四面体 OABC の体積を V とすると，四角錐 OABDC の体積は 5V。 -/
theorem part1 {O A B C D : Space} (h : Setting O A B C D) :
    pyramidVolume O A B D C = 5 * tetraVolume O A B C := by
  sorry

/-- (2) OD→ = -4a→ + 3b→ + 2c→。 -/
theorem part2 {O A B C D : Space} (h : Setting O A B C D) :
    D -ᵥ O = (-4 : ℝ) • (A -ᵥ O) + (3 : ℝ) • (B -ᵥ O) + (2 : ℝ) • (C -ᵥ O) := by
  sorry

/-- (3) 線分 AD と線分 BC の交点 P について，OP→ = (3/5)b→ + (2/5)c→。 -/
theorem part3 {O A B C D P : Space} (h : Setting O A B C D) (hP : IsP A B C D P) :
    P -ᵥ O = (3 / 5 : ℝ) • (B -ᵥ O) + (2 / 5 : ℝ) • (C -ᵥ O) := by
  sorry

/-- (4) 四面体 OABC が1辺の長さ1の正四面体のとき，OD = √15。 -/
theorem part4 {O A B C D : Space} (h : Setting O A B C D) (hr : IsRegularTetrahedron O A B C) :
    dist O D = √15 := by
  sorry

end NyushiMath.Tohoku.Y2025.Humanities.Problem03
