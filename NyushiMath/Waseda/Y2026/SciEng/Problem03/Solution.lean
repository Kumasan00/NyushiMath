module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem03

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(0, 0, 1)。 -/
def A : Space := !₂[0, 0, 1]

/-- 点 B(1, 1, 0)。 -/
def B : Space := !₂[1, 1, 0]

/-- 点 P(a, 0, 0)。 -/
def P (a : ℝ) : Space := !₂[a, 0, 0]

/-- 直線 ℓ：2 点 (0, 2, 0)，(0, 0, 2) を通る直線。 -/
noncomputable def ℓ : AffineSubspace ℝ Space := line[ℝ, !₂[0, 2, 0], !₂[0, 0, 2]]

/-- 3 点 A，B，P が定める平面。 -/
noncomputable def plane (a : ℝ) : AffineSubspace ℝ Space := affineSpan ℝ {A, B, P a}

/-- (2)(3) の点 Q：平面 ABP と直線 ℓ の交点（(1) の答えを代入）。 -/
def Q (a : ℝ) : Space := !₂[0, a, 2 - a]

/-- 4 点 X，Y，Z，W が（この順に）四角形 XYZW を成す：どの 3 頂点も同一直線上になく（頂点は相異なり，
隣り合う 2 辺は一直線にならない），向かい合う辺（XY と ZW，YZ と WX）は共有点をもたない。 -/
def IsQuadrilateral (X Y Z W : Space) : Prop :=
  (¬ Collinear ℝ {X, Y, Z} ∧ ¬ Collinear ℝ {Y, Z, W} ∧
      ¬ Collinear ℝ {Z, W, X} ∧ ¬ Collinear ℝ {W, X, Y}) ∧
    Disjoint (segment ℝ X Y) (segment ℝ Z W) ∧ Disjoint (segment ℝ Y Z) (segment ℝ W X)

/-- (2) の対象：4 点 A，B，P，Q が四角形 APBQ を成し，線分 AB と線分 PQ が交わる。 -/
def Condition (a : ℝ) : Prop :=
  IsQuadrilateral A (P a) B (Q a) ∧ (segment ℝ A B ∩ segment ℝ (P a) (Q a)).Nonempty

/-- 四角形 APBQ（対角線 AB，PQ が交わるので，4 頂点の凸包）の面積
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def area (a : ℝ) : ℝ := (μHE[2] (convexHull ℝ {A, P a, B, Q a})).toReal

/-- (1) 平面 ABP と直線 ℓ の交点 Q はただ 1 つあり，その座標は (0, a, 2 - a)。 -/
theorem part1 (a : ℝ) : (plane a : Set Space) ∩ ℓ = {!₂[0, a, 2 - a]} := by
  sorry

/-- (2) 4 点 A，B，P，Q が四角形 APBQ を成し，線分 AB と線分 PQ が交わるための条件は 0 < a < 2。 -/
theorem part2 (a : ℝ) : Condition a ↔ 0 < a ∧ a < 2 := by
  sorry

/-- (3) a が (2) の条件を満たすとき，四角形 APBQ の面積は √(2a² - 2a + 2)。 -/
theorem part3 (a : ℝ) (h : Condition a) : area a = √(2 * a ^ 2 - 2 * a + 2) := by
  sorry

end NyushiMath.Waseda.Y2026.SciEng.Problem03
