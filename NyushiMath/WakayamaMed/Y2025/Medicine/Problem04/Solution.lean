module

public import Mathlib

/-!
# 和歌山県立医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2025.Medicine.Problem04

open MeasureTheory RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 折れ線 L：4点 (-1, 1)，(-3, 0)，(-1, -2)，(1, -2) をこの順に結んで得られる。 -/
def L : Set Plane :=
  segment ℝ !₂[-1, 1] !₂[-3, 0] ∪ segment ℝ !₂[-3, 0] !₂[-1, -2] ∪
    segment ℝ !₂[-1, -2] !₂[1, -2]

/-- 直線 l：y = ax。 -/
def l (a : ℝ) : Set Plane := {X | X 1 = a * X 0}

/-- 直線 m：l に直交する直線で原点を通るもの。ベクトル X - O が l 上の任意の2点 A, B を結ぶ
ベクトル B - A と直交する点 X 全体。 -/
def m (a : ℝ) : Set Plane := {X | ∀ A ∈ l a, ∀ B ∈ l a, ⟪X - O, B - A⟫ = 0}

/-- 折れ線 L と2直線 l，m の和集合。 -/
def boundary (a : ℝ) : Set Plane := L ∪ l a ∪ m a

/-- 折れ線 L と2直線 l，m で囲まれた部分：L，l，m のどれの上にもない点のうち，これらを
横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (a : ℝ) : Set Plane :=
  closure {X | X ∉ boundary a ∧ Bornology.IsBounded (connectedComponentIn (boundary a)ᶜ X)}

/-- 囲まれた部分の面積 S。 -/
noncomputable def S (a : ℝ) : ℝ := (volume (region a)).toReal

/-- (2) の対象：-1 ≤ a ≤ 1/2 の範囲で S を最大にする a 全体。 -/
def maximizers : Set ℝ :=
  {a | a ∈ Set.Icc (-1) (1 / 2) ∧ IsGreatest (S '' Set.Icc (-1) (1 / 2)) (S a)}

/-- (2) の対象：-1 ≤ a ≤ 1/2 の範囲で S を最小にする a 全体。 -/
def minimizers : Set ℝ :=
  {a | a ∈ Set.Icc (-1) (1 / 2) ∧ IsLeast (S '' Set.Icc (-1) (1 / 2)) (S a)}

/-- (1) S は，-1 ≤ a ≤ -1/2 のとき 9a/(2(2a - 1)) - 9/(2(a - 1))，-1/2 < a ≤ 0 のとき
2a + 9a/(2(2a - 1)) + 4，0 < a ≤ 1/2 のとき 2a - 9a/(2(a + 1)) + 4。 -/
theorem part1 {a : ℝ} (ha : a ∈ Set.Icc (-1) (1 / 2)) :
    S a =
      if a ≤ -(1 / 2) then 9 * a / (2 * (2 * a - 1)) - 9 / (2 * (a - 1))
      else if a ≤ 0 then 2 * a + 9 * a / (2 * (2 * a - 1)) + 4
      else 2 * a - 9 * a / (2 * (a + 1)) + 4 := by
  sorry

/-- (2) S は a = -1/4 のときだけ最大値 17/4 をとり，a = 1/2 のときだけ最小値 7/2 をとる。 -/
theorem part2 :
    IsGreatest (S '' Set.Icc (-1) (1 / 2)) (17 / 4) ∧ maximizers = {-(1 / 4)} ∧
      IsLeast (S '' Set.Icc (-1) (1 / 2)) (7 / 2) ∧ minimizers = {1 / 2} := by
  sorry

end NyushiMath.WakayamaMed.Y2025.Medicine.Problem04
