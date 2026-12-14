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

/-- 中線定理：AB の中点を M とすると，AP² + BP² = 2PM² + AB²/2。 -/
theorem f_eq_midpoint (A B P : Plane) :
    f A B P = 2 * dist P (midpoint ℝ A B) ^ 2 + dist A B ^ 2 / 2 := by
  have := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq P A B
  rw [f, dist_comm A P, dist_comm B P, this]
  ring

/-- AB の中点を M とすると，OM = 1/2（中線定理を P = O に用いる）。 -/
theorem dist_center_midpoint {O A B : Plane} (h : Setting O A B) :
    dist O (midpoint ℝ A B) = 1 / 2 := by
  obtain ⟨hA, hB, hAB⟩ := h
  rw [C, mem_sphere] at hA hB
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have := f_eq_midpoint A B O
  rw [f, hA, hB, hAB, h3] at this
  have hsq : dist O (midpoint ℝ A B) ^ 2 = (1 / 2) ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero).1 hsq

/-- P が C 上にあれば，PM ≤ PO + OM = 3/2。 -/
theorem dist_midpoint_le {O A B P : Plane} (h : Setting O A B) (hP : P ∈ C O) :
    dist P (midpoint ℝ A B) ≤ 3 / 2 := by
  rw [C, mem_sphere] at hP
  have := dist_triangle P O (midpoint ℝ A B)
  rw [hP, dist_center_midpoint h] at this
  linarith

/-- 直線 MO 上で O に関して M と反対側にある C 上の点 P₀ = O + 2(O - M) は，P₀M = 3/2 をみたす。 -/
theorem exists_far {O A B : Plane} (h : Setting O A B) :
    ∃ P ∈ C O, dist P (midpoint ℝ A B) = 3 / 2 := by
  have hOM := dist_center_midpoint h
  rw [dist_eq_norm] at hOM
  refine ⟨O + (2 : ℝ) • (O - midpoint ℝ A B), ?_, ?_⟩
  · rw [C, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hOM]
    norm_num
  · rw [dist_eq_norm,
      show O + (2 : ℝ) • (O - midpoint ℝ A B) - midpoint ℝ A B = (3 : ℝ) • (O - midpoint ℝ A B) by
        module,
      norm_smul, hOM]
    norm_num

/-- P が円周 C 上を動くとき，AP² + BP² の最大値は 6。 -/
theorem main {O A B : Plane} (h : Setting O A B) : IsGreatest (f A B '' C O) 6 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hAB := h.2.2
  constructor
  · obtain ⟨P, hP, hPM⟩ := exists_far h
    refine ⟨P, hP, ?_⟩
    rw [f_eq_midpoint, hPM, hAB, h3]
    norm_num
  · rintro _ ⟨P, hP, rfl⟩
    have hPM := dist_midpoint_le h hP
    rw [f_eq_midpoint, hAB, h3]
    nlinarith [dist_nonneg (x := P) (y := midpoint ℝ A B)]

namespace Alt.Vector

open RealInnerProductSpace

/-- a = OA，b = OB とすると，|a - b|² = 3 より a・b = -1/2。 -/
theorem inner_eq {O A B : Plane} (h : Setting O A B) : ⟪A - O, B - O⟫ = -1 / 2 := by
  obtain ⟨hA, hB, hAB⟩ := h
  rw [C, mem_sphere, dist_eq_norm] at hA hB
  rw [dist_eq_norm] at hAB
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have := norm_sub_sq_real (A - O) (B - O)
  rw [show A - O - (B - O) = A - B by abel, hAB, hA, hB, h3] at this
  linarith

/-- |a + b|² = |a|² + 2a・b + |b|² = 1 より |a + b| = 1。 -/
theorem norm_add_eq {O A B : Plane} (h : Setting O A B) : ‖(A - O) + (B - O)‖ = 1 := by
  have hi := inner_eq h
  obtain ⟨hA, hB, _⟩ := h
  rw [C, mem_sphere, dist_eq_norm] at hA hB
  have hsq : ‖(A - O) + (B - O)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_add_sq_real, hA, hB, hi]
    norm_num
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 hsq

/-- p = OP（|p| = 1）とすると，AP² + BP² = |a - p|² + |b - p|² = 4 - 2p・(a + b)。 -/
theorem f_eq {O A B P : Plane} (h : Setting O A B) (hP : P ∈ C O) :
    f A B P = 4 - 2 * ⟪P - O, (A - O) + (B - O)⟫ := by
  obtain ⟨hA, hB, _⟩ := h
  rw [C, mem_sphere, dist_eq_norm] at hA hB hP
  rw [f, dist_eq_norm, dist_eq_norm, show A - P = (A - O) - (P - O) by abel,
    show B - P = (B - O) - (P - O) by abel, norm_sub_sq_real (A - O), norm_sub_sq_real (B - O),
    hA, hB, hP, inner_add_right, real_inner_comm (A - O), real_inner_comm (B - O)]
  ring

/-- 別解（ベクトル）：P が円周 C 上を動くとき，AP² + BP² の最大値は 6。 -/
theorem main {O A B : Plane} (h : Setting O A B) : IsGreatest (f A B '' C O) 6 := by
  have hm := norm_add_eq h
  constructor
  · -- p = -(a + b) のとき p・(a + b) = -|a + b|² = -1
    have hP : O - ((A - O) + (B - O)) ∈ C O := by
      rw [C, mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, hm]
    refine ⟨_, hP, ?_⟩
    rw [f_eq h hP, sub_sub_cancel_left, inner_neg_left, real_inner_self_eq_norm_sq, hm]
    norm_num
  · -- p・(a + b) ≥ -|p||a + b| = -1
    rintro _ ⟨P, hP, rfl⟩
    have hP' := hP
    rw [C, mem_sphere, dist_eq_norm] at hP'
    have := neg_le_of_abs_le (abs_real_inner_le_norm (P - O) ((A - O) + (B - O)))
    rw [hP', hm] at this
    rw [f_eq h hP]
    linarith

end Alt.Vector

end NyushiMath.Kyushu.Y2025.Humanities.Problem02
