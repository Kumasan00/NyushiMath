module

public import Mathlib

/-!
# 北海道大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.LateScience.Problem04

open MeasureTheory Real EuclideanGeometry RealInnerProductSpace

/-- (1) ∫ t√(1 - t²) dt = -(1/3)(1 - t²)^{3/2} + K（K は積分定数）。 -/
theorem part1 (F : ℝ → ℝ) :
    (∀ t ∈ Set.Ioo (-1) 1, HasDerivAt F (t * √(1 - t ^ 2)) t) ↔
      ∃ K, ∀ t ∈ Set.Ioo (-1) 1, F t = -(1 / 3) * (1 - t ^ 2) ^ ((3 : ℝ) / 2) + K := by
  sorry

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 中心 c，半径 1 で，ベクトル n に垂直な平面上の円板：c を通り n に垂直な平面上の点で，
c からの距離が 1 以下のもの全体。 -/
def disk (c n : Space) : Set Space := {X | ⟪X - c, n⟫ = 0 ∧ dist X c ≤ 1}

/-- 円板 `disk c n` の周：c を通り n に垂直な平面上の点で，c からの距離が 1 のもの全体。 -/
def rim (c n : Space) : Set Space := {X | ⟪X - c, n⟫ = 0 ∧ dist X c = 1}

/-- 底面 T：中心 O，半径 1 で，直線 OO' に垂直な円板（O' は U の中心）。 -/
def T (O O' : Space) : Set Space := disk O (O' - O)

/-- 底面 U：中心 O'，半径 1 で，直線 OO' に垂直な円板。 -/
def U (O O' : Space) : Set Space := disk O' (O' - O)

/-- 底面 T，U をもつ直円柱 S：T 上の点 X と U 上の点 Y で，XY が中心を結ぶ線分 OO' と平行で同じ
長さ（Y - X = O' - O）であるものを結ぶ線分（母線）の和集合。 -/
def S (O O' : Space) : Set Space :=
  {P | ∃ X ∈ T O O', ∃ Y ∈ U O O', Y - X = O' - O ∧ P ∈ segment ℝ X Y}

/-- 設定：S の高さは 1（OO' = 1），A，B は T の周上の 2 点で直線 AB と O との距離は √2/2，
C は O から直線 AB に下ろした垂線と直線 AB の交点，D は U の周上の点で CD ⊥ AB かつ ∠OCD は鋭角。 -/
def Setting (O O' A B C D : Space) : Prop :=
  dist O O' = 1 ∧
    A ∈ rim O (O' - O) ∧ B ∈ rim O (O' - O) ∧ A ≠ B ∧
    Metric.infDist O (line[ℝ, A, B] : Set Space) = √2 / 2 ∧
    C ∈ line[ℝ, A, B] ∧ ⟪O - C, B - A⟫ = 0 ∧
    D ∈ rim O' (O' - O) ∧ ⟪D - C, B - A⟫ = 0 ∧ ∠ O C D < π / 2

/-- 3 点 A，B，D を含む平面 α。 -/
noncomputable def α (A B D : Space) : AffineSubspace ℝ Space := affineSpan ℝ {A, B, D}

/-- S を α で分割してできる 2 つの立体のうち O を含む方 V：S から α を除いた集合の，O を含む
連結成分の閉包（切り口を含める）。 -/
noncomputable def V (O O' A B D : Space) : Set Space :=
  closure (connectedComponentIn (S O O' \ (α A B D : Set Space)) O)

/-- 点 E において直線 OC と垂直に交わる平面 β：E を通り，方向が直線 OC の方向の直交補空間である
平面。 -/
noncomputable def β (O C E : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' E (line[ℝ, O, C]).directionᗮ

/-- 条件を満たす配置が存在する。 -/
theorem exists_setting : ∃ O O' A B C D : Space, Setting O O' A B C D := by
  sorry

/-- (2) 直線 OC と V の共通部分の点 E について，t = CE - √2/2 のとりうる値の範囲は
-√2/2 ≤ t ≤ 1 で，β による V の切り口の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は
2(√2t + 1)√(1 - t²)/(√2 + 1)。 -/
theorem part2 {O O' A B C D : Space} (h : Setting O O' A B C D) :
    (∀ t, (∃ E ∈ (line[ℝ, O, C] : Set Space) ∩ V O O' A B D, dist C E - √2 / 2 = t) ↔
      t ∈ Set.Icc (-(√2 / 2)) 1) ∧
    ∀ E ∈ (line[ℝ, O, C] : Set Space) ∩ V O O' A B D, ∀ t, dist C E - √2 / 2 = t →
      (μHE[2] ((β O C E : Set Space) ∩ V O O' A B D)).toReal =
        2 * (√2 * t + 1) * √(1 - t ^ 2) / (√2 + 1) := by
  sorry

/-- (3) V の体積は (√2 - 1)(3π/4 + 5/6)。 -/
theorem part3 {O O' A B C D : Space} (h : Setting O O' A B C D) :
    (volume (V O O' A B D)).toReal = (√2 - 1) * (3 * π / 4 + 5 / 6) := by
  sorry

end NyushiMath.Hokkaido.Y2025.LateScience.Problem04
