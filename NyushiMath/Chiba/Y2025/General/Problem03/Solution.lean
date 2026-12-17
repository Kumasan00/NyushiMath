module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem03

open EuclideanGeometry RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 A(0, 2)。 -/
noncomputable def A : Plane := !₂[0, 2]

/-- 点 B(-√3, -1)。 -/
noncomputable def B : Plane := !₂[-√3, -1]

/-- 点 C(√3, -1)。 -/
noncomputable def C : Plane := !₂[√3, -1]

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 円 S は三角形 ABC の内接円：3辺 AB，BC，CA のそれぞれに，その辺上の点で接する（辺を含む
直線との共有点がただ1つで，それが辺上にある）。 -/
def IsIncircle (S : Sphere Plane) : Prop :=
  (∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set Plane) ∩ S = {Q}) ∧
    (∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set Plane) ∩ S = {Q}) ∧
    (∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set Plane) ∩ S = {Q})

/-- 三角形 ABC の内接円が存在する。 -/
theorem exists_isIncircle : ∃ S, IsIncircle S := by
  sorry

/-- 点 P は円 S 上にあり，2点 D，E は PB→ = AD→，PO→ = CE→ を満たす。 -/
def Setting (S : Sphere Plane) (P D E : Plane) : Prop :=
  P ∈ S ∧ B -ᵥ P = D -ᵥ A ∧ O -ᵥ P = E -ᵥ C

/-- 円 S 上の各点 P に対して，PB→ = AD→，PO→ = CE→ を満たす D，E がとれる。 -/
theorem exists_setting {S : Sphere Plane} {P : Plane} (hP : P ∈ S) : ∃ D E, Setting S P D E :=
  ⟨(B -ᵥ P) +ᵥ A, (O -ᵥ P) +ᵥ C, hP, (vadd_vsub _ _).symm, (vadd_vsub _ _).symm⟩

/-- (1) P が三角形 ABC の内接円 S 上にあるとき，PD→ と PE→ の内積は点 P の位置によらず 0
である。 -/
theorem part1 {S : Sphere Plane} (hS : IsIncircle S) {P D E : Plane} (h : Setting S P D E) :
    ⟪D -ᵥ P, E -ᵥ P⟫ = 0 := by
  sorry

/-- (2) の対象：点 P が円 S 上を1周するときの，線分 DE の中点 M の軌跡。 -/
def locus (S : Sphere Plane) : Set Plane :=
  {M | ∃ P D E, Setting S P D E ∧ M = midpoint ℝ D E}

/-- (2) 点 P が三角形 ABC の内接円 S 上を1周するとき，M の軌跡は原点を中心とする半径1の円周
である。 -/
theorem part2 {S : Sphere Plane} (hS : IsIncircle S) : locus S = Metric.sphere O 1 := by
  sorry

end NyushiMath.Chiba.Y2025.General.Problem03
