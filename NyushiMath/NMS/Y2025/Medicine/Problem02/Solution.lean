module

public import Mathlib

/-!
# 日本医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/Medicine/Problem02/README.md)

原点 O は `0` で，a→ = OA→，b→ = OB→，c→ = OC→，OH→，OI→ はそれぞれ `A`，`B`，`C`，`H`，`I` で表す。
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.Medicine.Problem02

open MeasureTheory EuclideanGeometry RealInnerProductSpace

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 四面体 OABC（O は原点。4点は同一平面上にない）で，OA = OB = AB = 1，AC = 2，
OC = BC = √3。 -/
def IsTetrahedron (A B C : Space) : Prop :=
  AffineIndependent ℝ ![0, A, B, C] ∧
    dist 0 A = 1 ∧ dist 0 B = 1 ∧ dist A B = 1 ∧ dist A C = 2 ∧ dist 0 C = √3 ∧ dist B C = √3

/-- D は線分 OA を x : (1 - x) に内分する点。 -/
noncomputable def D (A : Space) (x : ℝ) : Space := AffineMap.lineMap 0 A x

/-- H は点 O から平面 ABC に下ろした垂線 OH の足：H は平面 ABC 上にあり，直線 OH は平面 ABC に
垂直である。 -/
def IsH (A B C H : Space) : Prop :=
  H ∈ affineSpan ℝ {A, B, C} ∧ line[ℝ, 0, H].direction ⟂ (affineSpan ℝ {A, B, C}).direction

/-- 平面 ABC 上の円（平面 ABC 上の点を中心とする球面 ω の，平面 ABC による切り口）は三角形 ABC の
内接円：3辺 AB，BC，CA のそれぞれに，その辺上の点で接する（辺を含む直線との共有点がただ1つで，
それが辺上にある。直線は平面 ABC に含まれるので，円との共有点は ω との共有点と同じ）。 -/
def IsIncircle (A B C : Space) (ω : Sphere Space) : Prop :=
  ω.center ∈ affineSpan ℝ {A, B, C} ∧
    (∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set Space) ∩ ω = {Q}) ∧
    (∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set Space) ∩ ω = {Q}) ∧
    (∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set Space) ∩ ω = {Q})

/-- I は三角形 ABC の内心（内接円の中心）。 -/
def IsI (A B C I : Space) : Prop := ∃ ω, IsIncircle A B C ω ∧ ω.center = I

/-- 三角形 DHI（3頂点の凸包）の面積 S（2次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def S (A H I : Space) (x : ℝ) : ℝ := (μHE[2] (convexHull ℝ {D A x, H, I})).toReal

/-- 条件を満たす四面体 OABC が存在する。 -/
theorem exists_isTetrahedron : ∃ A B C, IsTetrahedron A B C := by
  sorry

/-- 点 O から平面 ABC に垂線 OH を下ろせる。 -/
theorem exists_isH {A B C : Space} (h : IsTetrahedron A B C) : ∃ H, IsH A B C H := by
  sorry

/-- 三角形 ABC の内心 I が存在する。 -/
theorem exists_isI {A B C : Space} (h : IsTetrahedron A B C) : ∃ I, IsI A B C I := by
  sorry

/-- 問1 (ア) a→・b→ = 1/2，(イ) b→・c→ = 1/2，(ウ) c→・a→ = 0。 -/
theorem part1 {A B C : Space} (h : IsTetrahedron A B C) :
    ⟪A, B⟫ = 1 / 2 ∧ ⟪B, C⟫ = 1 / 2 ∧ ⟪C, A⟫ = 0 := by
  sorry

/-- 問2 (エ)(オ)(カ) OH→ = (1/2)a→ + (1/3)b→ + (1/6)c→。 -/
theorem part2 {A B C H : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H) :
    H = (1 / 2 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C := by
  sorry

/-- 問3 (キ)(ク)(ケ) OI→ = ((√3 - 1)/2)a→ + ((3 - √3)/3)b→ + ((3 - √3)/6)c→。 -/
theorem part3 {A B C I : Space} (h : IsTetrahedron A B C) (hI : IsI A B C I) :
    I = ((√3 - 1) / 2) • A + ((3 - √3) / 3) • B + ((3 - √3) / 6) • C := by
  sorry

/-- 問4 0 < x < 1 のとき，S = √2/24 となる x の値は (2 - √3)/4 である。 -/
theorem part4 {A B C H I : Space} (h : IsTetrahedron A B C) (hH : IsH A B C H)
    (hI : IsI A B C I) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    S A H I x = √2 / 24 ↔ x = (2 - √3) / 4 := by
  sorry

end NyushiMath.NMS.Y2025.Medicine.Problem02
