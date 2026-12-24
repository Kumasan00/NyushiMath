module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 商学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Commerce/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Commerce.Problem03

open Affine MeasureTheory RealInnerProductSpace

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 底面を含む平面：O を通り，直線 OP に垂直な平面（V は直円錐なので，頂点 P と底面の中心 O を結ぶ直線は
底面に垂直）。 -/
noncomputable def basePlane (O P : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' O (ℝ ∙ (P - O))ᗮ

/-- 円 S：底面を含む平面上の，O を中心とする半径 1 の円。 -/
def S (O P : Space) : Set Space := {X | X ∈ basePlane O P ∧ dist X O = 1}

/-- 直円錐 V：頂点 P と，円 S の周および内部の点 Y を結ぶ線分の和集合。 -/
def V (O P : Space) : Set Space :=
  {X | ∃ Y ∈ basePlane O P, dist Y O ≤ 1 ∧ X ∈ segment ℝ P Y}

/-- 設定：P は底面の中心 O と異なり，円 S の周上の 4 点 A，B，C，D は AB = CD = 2，AB ⊥ CD をみたし，
PA = 6。 -/
def Setting (O P A B C D : Space) : Prop :=
  P ≠ O ∧ (A ∈ S O P ∧ B ∈ S O P ∧ C ∈ S O P ∧ D ∈ S O P) ∧
    (dist A B = 2 ∧ dist C D = 2) ∧ ⟪B - A, D - C⟫ = 0 ∧ dist P A = 6

/-- α は，直線 CD を含み，PA と平行な（PA の方向を含む）平面。 -/
def IsAlpha (P A C D : Space) (α : AffineSubspace ℝ Space) : Prop :=
  Module.finrank ℝ α.direction = 2 ∧ line[ℝ, C, D] ≤ α ∧ A - P ∈ α.direction

/-- β は，円 S と平行な平面で，V との共通部分が半径 r の円（周と内部）となるもの β_r（底面を含む平面は
r = 1 の場合として含める）。 -/
def IsBeta (O P : Space) (r : ℝ) (β : AffineSubspace ℝ Space) : Prop :=
  β ∥ basePlane O P ∧ 0 < r ∧
    ∃ Q ∈ β, (β : Set Space) ∩ V O P = {X | X ∈ β ∧ dist X Q ≤ r}

/-- α と β の交線と V の共通部分が線分 XY（X ≠ Y）。 -/
def IsSection (O P : Space) (α β : AffineSubspace ℝ Space) (X Y : Space) : Prop :=
  X ≠ Y ∧ ((α ⊓ β : AffineSubspace ℝ Space) : Set Space) ∩ V O P = segment ℝ X Y

/-- α_t：線分 AB を t : (1 - t) に内分する点を通り，α と平行な平面。 -/
noncomputable def alphaT (A B : Space) (α : AffineSubspace ℝ Space) (t : ℝ) :
    AffineSubspace ℝ Space :=
  AffineSubspace.mk' (AffineMap.lineMap A B t) α.direction

/-- 設定をみたす配置と平面 α が存在する。 -/
theorem exists_setting :
    ∃ (O P A B C D : Space) (α : AffineSubspace ℝ Space), Setting O P A B C D ∧
      IsAlpha P A C D α := by
  sorry

/-- 1/2 < r ≦ 1 のとき，β_r が存在し，α と β_r の交線と V の共通部分は線分となる。 -/
theorem exists_isSection {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) {r : ℝ} (hr : r ∈ Set.Ioc (1 / 2) 1) :
    ∃ β X Y, IsBeta O P r β ∧ IsSection O P α β X Y := by
  sorry

/-- (1) α と β_r の交線と V の共通部分が線分 XY となるとき，その長さは l = 2√(2r - 1)，直線 XY と点 O の距離は
d = 6(1 - r)。 -/
theorem part1 {O P A B C D : Space} {α β : AffineSubspace ℝ Space} {r : ℝ} {X Y : Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) (hβ : IsBeta O P r β)
    (hXY : IsSection O P α β X Y) :
    dist X Y = 2 * √(2 * r - 1) ∧
      Metric.infDist O (line[ℝ, X, Y] : Set Space) = 6 * (1 - r) := by
  sorry

/-- (2) 0 < t < 1 のとき，α_t と V の共通部分の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）の
最大値は 3√3。 -/
theorem part2 {O P A B C D : Space} {α : AffineSubspace ℝ Space}
    (h : Setting O P A B C D) (hα : IsAlpha P A C D α) :
    IsGreatest ((fun t ↦ (μHE[2] ((alphaT A B α t : Set Space) ∩ V O P)).toReal) '' Set.Ioo 0 1)
      (3 * √3) := by
  sorry

end NyushiMath.Waseda.Y2026.Commerce.Problem03
