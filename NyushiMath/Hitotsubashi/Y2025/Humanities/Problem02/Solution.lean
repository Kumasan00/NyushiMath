module

public import Mathlib

/-!
# 一橋大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem02

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点を中心とする半径 3 の円 C₁。 -/
noncomputable def C₁ : Set Plane := Metric.sphere 0 3

/-- 点 P を中心とする半径 1 の円 C₂。 -/
noncomputable def C₂ (P : Plane) : Set Plane := Metric.sphere P 1

/-- P は直線 x = 2 上の点。 -/
def OnLine (P : Plane) : Prop := P 0 = 2

/-- C₁ と C₂ が共有点を 2 つ持つ。 -/
def TwoCommon (P : Plane) : Prop := (C₁ ∩ C₂ P).ncard = 2

/-- (1) C₁ と C₂ が共有点を 2 つ持つような P の y 座標の範囲は
-2√3 < y < 0，0 < y < 2√3。 -/
theorem part1 (s : ℝ) :
    (∃ P, OnLine P ∧ TwoCommon P ∧ P 1 = s) ↔
      s ∈ Set.Ioo (-2 * √3) 0 ∪ Set.Ioo 0 (2 * √3) := by
  sorry

/-- Q は，C₁ と C₂ の 2 つの共有点 A, B を通る直線 ℓ に関して P と対称な点（P が ℓ 上に
あるときは，鏡映で P は動かないので Q = P）。 -/
def IsQ (P Q : Plane) : Prop :=
  ∃ A B, A ≠ B ∧ A ∈ C₁ ∩ C₂ P ∧ B ∈ C₁ ∩ C₂ P ∧
    Q = EuclideanGeometry.reflection line[ℝ, A, B] P

/-- (2) P の y 座標が (1) の範囲を動くとき，Q の軌跡は円 (x - 2)² + y² = 4 の
1 < x < 4 の部分。 -/
theorem part2 :
    {Q | ∃ P, OnLine P ∧ TwoCommon P ∧ IsQ P Q} =
      {X : Plane | (X 0 - 2) ^ 2 + X 1 ^ 2 = 4 ∧ 1 < X 0 ∧ X 0 < 4} := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem02
