module

public import Mathlib

/-!
# 球面上の内積の和と円（東北大学 2026年度入試 後期 理系 第1問 (2)(3)・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Common/SphereDotProducts/README.md)

理系 (2)(3) が文系と共通。理系 (1) は `NyushiMath.Tohoku.Y2026.LateScience.Problem01` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Common.SphereDotProducts

open Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 球面 S：原点 O を中心とする半径 1 の球面。 -/
noncomputable def S : Set Space := Metric.sphere 0 1

/-- 点 A(1, 0, 0)，B(0, 1, 0)，C(0, 0, 1)。 -/
def A : Space := !₂[1, 0, 0]
@[inherit_doc A] def B : Space := !₂[0, 1, 0]
@[inherit_doc A] def C : Space := !₂[0, 0, 1]

/-- 点 D(1, 2, 3)。 -/
def D : Space := !₂[1, 2, 3]

/-- 内積の和 w = AP→·BP→ + BP→·CP→ + CP→·AP→。 -/
noncomputable def w (P : Space) : ℝ :=
  inner ℝ (P - A) (P - B) + inner ℝ (P - B) (P - C) + inner ℝ (P - C) (P - A)

/-- 球面 S 上の点 P で w = 1 を満たすもの全体（(2) の円）。 -/
noncomputable def wCircle : Set Space := {P | P ∈ S ∧ w P = 1}

/-- P に対する |PD→|²。 -/
noncomputable def pdSq (P : Space) : ℝ := ‖D - P‖ ^ 2

/-- (3) の対象：P が (2) の円周上を動くとき |PD→|² を最大にする点 P 全体。 -/
def pdSqMaximizers : Set Space := {P | P ∈ wCircle ∧ IsGreatest (pdSq '' wCircle) (pdSq P)}

/-- (3) の対象：P が (2) の円周上を動くとき |PD→|² を最小にする点 P 全体。 -/
def pdSqMinimizers : Set Space := {P | P ∈ wCircle ∧ IsLeast (pdSq '' wCircle) (pdSq P)}

/-- (2) 球面 S 上の点 P で w = 1 を満たすもの全体は，ある平面上の，
中心 (1/3, 1/3, 1/3)，半径 √(2/3) の円である。 -/
theorem part2 :
    ∃ H : AffineSubspace ℝ Space, Module.finrank ℝ H.direction = 2 ∧
      !₂[1 / 3, 1 / 3, 1 / 3] ∈ H ∧
      wCircle = {X | X ∈ H ∧ dist X !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3)} := by
  sorry

/-- (3) |PD→|² の最大値は 11 + 4/√3 で，それを与える点は P(1/3 + 1/√3, 1/3, 1/3 - 1/√3)。
最小値は 11 - 4/√3 で，それを与える点は P(1/3 - 1/√3, 1/3, 1/3 + 1/√3)。 -/
theorem part3 :
    IsGreatest (pdSq '' wCircle) (11 + 4 / √3) ∧
      pdSqMaximizers = {!₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3]} ∧
      IsLeast (pdSq '' wCircle) (11 - 4 / √3) ∧
      pdSqMinimizers = {!₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3]} := by
  sorry

end NyushiMath.Tohoku.Y2026.Common.SphereDotProducts
