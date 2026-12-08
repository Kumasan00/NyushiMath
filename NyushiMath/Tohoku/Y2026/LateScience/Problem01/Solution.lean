module

public import Mathlib
public import NyushiMath.Tohoku.Y2026.Common.SphereDotProducts.Solution

/-!
# 東北大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem01/README.md)

(2)(3) は文系 第1問 (1)(2) と共通。設定と証明は `NyushiMath.Tohoku.Y2026.Common.SphereDotProducts`
にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem01

open NyushiMath.Tohoku.Y2026.Common.SphereDotProducts Real

/-- (1) の対象：P が球面 S 上を動くとき w を最大にする点 P 全体。 -/
def wMaximizers : Set Space := {P | P ∈ S ∧ IsGreatest (w '' S) (w P)}

/-- (1) の対象：P が球面 S 上を動くとき w を最小にする点 P 全体。 -/
def wMinimizers : Set Space := {P | P ∈ S ∧ IsLeast (w '' S) (w P)}

/-- (1) w の最大値は 3 + 2√3 で，それを与える点は P(-1/√3, -1/√3, -1/√3)。
最小値は 3 - 2√3 で，それを与える点は P(1/√3, 1/√3, 1/√3)。 -/
theorem part1 :
    IsGreatest (w '' S) (3 + 2 * √3) ∧ wMaximizers = {!₂[-1 / √3, -1 / √3, -1 / √3]} ∧
      IsLeast (w '' S) (3 - 2 * √3) ∧ wMinimizers = {!₂[1 / √3, 1 / √3, 1 / √3]} := by
  sorry

/-- (2) 球面 S 上の点 P で w = 1 を満たすもの全体は，ある平面上の，
中心 (1/3, 1/3, 1/3)，半径 √(2/3) の円である。 -/
theorem part2 :
    ∃ H : AffineSubspace ℝ Space, Module.finrank ℝ H.direction = 2 ∧
      !₂[1 / 3, 1 / 3, 1 / 3] ∈ H ∧
      wCircle = {X | X ∈ H ∧ dist X !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3)} :=
  Common.SphereDotProducts.part2

/-- (3) |PD→|² の最大値は 11 + 4/√3 で，それを与える点は P(1/3 + 1/√3, 1/3, 1/3 - 1/√3)。
最小値は 11 - 4/√3 で，それを与える点は P(1/3 - 1/√3, 1/3, 1/3 + 1/√3)。 -/
theorem part3 :
    IsGreatest (pdSq '' wCircle) (11 + 4 / √3) ∧
      pdSqMaximizers = {!₂[1 / 3 + 1 / √3, 1 / 3, 1 / 3 - 1 / √3]} ∧
      IsLeast (pdSq '' wCircle) (11 - 4 / √3) ∧
      pdSqMinimizers = {!₂[1 / 3 - 1 / √3, 1 / 3, 1 / 3 + 1 / √3]} :=
  Common.SphereDotProducts.part3

end NyushiMath.Tohoku.Y2026.LateScience.Problem01
