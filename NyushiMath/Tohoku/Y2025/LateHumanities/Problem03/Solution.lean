module

public import Mathlib

/-!
# 東北大学 2025年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateHumanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateHumanities.Problem03

open Metric Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 A(0, 1)，B(-√3/2, -1/2)。 -/
noncomputable def A : Plane := !₂[0, 1]
@[inherit_doc A] noncomputable def B : Plane := !₂[-√3 / 2, -1 / 2]

/-- 原点を中心とする半径 1 の円 S。 -/
noncomputable def S : Set Plane := sphere 0 1

/-- S 上を動く点 P に対し l = AP · BP。 -/
noncomputable def l (P : Plane) : ℝ := dist A P * dist B P

/-- 問いの対象：S 上で l の値を最大にする点 C 全体。 -/
def maximizers : Set Plane := {C | C ∈ S ∧ IsGreatest (l '' S) (l C)}

/-- l の値を最大にする点 C は C(√3/2, -1/2) ただ1つで，AC · BC = 3。 -/
theorem main : maximizers = {!₂[√3 / 2, -1 / 2]} ∧ IsGreatest (l '' S) 3 := by
  sorry

end NyushiMath.Tohoku.Y2025.LateHumanities.Problem03
