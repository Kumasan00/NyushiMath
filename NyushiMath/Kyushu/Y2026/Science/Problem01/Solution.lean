module

public import Mathlib

/-!
# 九州大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Science.Problem01

open Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := 0

/-- 点 P(1, 0, √3)。 -/
noncomputable def P : Space := !₂[1, 0, √3]

/-- 球 S：原点 O を中心とする半径 3 の球面。 -/
noncomputable def S : Set Space := Metric.sphere O 3

/-- 平面 T は直線 OP と直交する平面：T の方向が直線 OP の方向の直交補空間。 -/
def IsPerpOP (T : AffineSubspace ℝ Space) : Prop :=
  T.direction = (line[ℝ, O, P]).directionᗮ

/-- 平面 T と S の共通部分。 -/
noncomputable def C (T : AffineSubspace ℝ Space) : Set Space := (T : Set Space) ∩ S

/-- T と S の共通部分は，中心 c，半径 1 の円：c は T 上の点で，共通部分は T 上の点で c からの
距離が 1 であるもの全体。 -/
def IsUnitCircle (T : AffineSubspace ℝ Space) (c : Space) : Prop :=
  c ∈ T ∧ C T = (T : Set Space) ∩ Metric.sphere c 1

/-- 設定：T₁，T₂ は直線 OP と直交する相異なる2つの平面，C₁ = T₁ ∩ S，C₂ = T₂ ∩ S は
どちらも半径 1 の円で，その中心 c₁，c₂ の z 座標はそれぞれ正，負。 -/
def Setting (T₁ T₂ : AffineSubspace ℝ Space) (c₁ c₂ : Space) : Prop :=
  IsPerpOP T₁ ∧ IsPerpOP T₂ ∧ T₁ ≠ T₂ ∧ IsUnitCircle T₁ c₁ ∧ IsUnitCircle T₂ c₂ ∧
    0 < c₁ 2 ∧ c₂ 2 < 0

/-- 円 C₁，C₂ を底面とする円柱の側面：C₁ 上の点 X と C₂ 上の点 Y で，XY が中心を結ぶ線分と
平行で同じ長さ（Y - X = c₂ - c₁）であるものを結ぶ線分（母線）の和集合。 -/
def lateral (T₁ T₂ : AffineSubspace ℝ Space) (c₁ c₂ : Space) : Set Space :=
  {Q | ∃ X ∈ C T₁, ∃ Y ∈ C T₂, Y - X = c₂ - c₁ ∧ Q ∈ segment ℝ X Y}

/-- 平面 z = 0。 -/
def zPlane : Set Space := {X | X 2 = 0}

/-- 条件を満たす平面 T₁，T₂ と円の中心 c₁，c₂ が存在する。 -/
theorem exists_setting : ∃ T₁ T₂ c₁ c₂, Setting T₁ T₂ c₁ c₂ := by
  sorry

/-- (1) 円 C₁ の中心は (√2, 0, √6)，円 C₂ の中心は (-√2, 0, -√6)。 -/
theorem part1 {T₁ T₂ : AffineSubspace ℝ Space} {c₁ c₂ : Space} (h : Setting T₁ T₂ c₁ c₂) :
    c₁ = !₂[√2, 0, √6] ∧ c₂ = !₂[-√2, 0, -√6] := by
  sorry

/-- (2) 円柱の側面を平面 z = 0 で切った切り口は，曲線 (3/4)x² + y² = 1，z = 0。 -/
theorem part2 {T₁ T₂ : AffineSubspace ℝ Space} {c₁ c₂ : Space} (h : Setting T₁ T₂ c₁ c₂) :
    lateral T₁ T₂ c₁ c₂ ∩ zPlane = {X | X 2 = 0 ∧ 3 / 4 * X 0 ^ 2 + X 1 ^ 2 = 1} := by
  sorry

end NyushiMath.Kyushu.Y2026.Science.Problem01
