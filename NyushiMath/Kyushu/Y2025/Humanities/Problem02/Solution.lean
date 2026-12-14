module

public import Mathlib

/-!
# 九州大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Humanities.Problem02

open Metric Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O を中心とする半径 1 の円周 C。 -/
noncomputable def C (O : Plane) : Set Plane := sphere O 1

/-- 円周 C 上の 2 点 A，B は AB = √3 をみたす。 -/
def Setting (O A B : Plane) : Prop := A ∈ C O ∧ B ∈ C O ∧ dist A B = √3

/-- 点 P に対する AP² + BP²。 -/
noncomputable def f (A B P : Plane) : ℝ := dist A P ^ 2 + dist B P ^ 2

/-- 問題の条件をみたす点 O，A，B が存在する：O(0, 0)，A(1, 0)，B(-1/2, √3/2)。 -/
theorem exists_setting : ∃ O A B : Plane, Setting O A B := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨0, !₂[1, 0], !₂[-1 / 2, √3 / 2], ?_, ?_, ?_⟩ <;>
    simp only [C, mem_sphere, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
      PiLp.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · norm_num
  · rw [Real.sqrt_eq_one]
    linear_combination h3 / 4
  · congr 1
    linear_combination h3 / 4

/-- P が円周 C 上を動くとき，AP² + BP² の最大値は 6。 -/
theorem main {O A B : Plane} (h : Setting O A B) : IsGreatest (f A B '' C O) 6 := by
  sorry

end NyushiMath.Kyushu.Y2025.Humanities.Problem02
