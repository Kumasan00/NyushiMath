module

public import Mathlib
import NyushiMath.Lib.Trigonometric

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

namespace Alt.Coordinate

open RealInnerProductSpace

/-- 一般性を失わない：合同変換（等長写像）で O を原点 (0, 0)，A を (-√3/2, -1/2)，B を
(√3/2, -1/2) に写せる。AB 方向の単位ベクトル u = (√3/3)AB と，AB の中点 M から O への向きの
単位ベクトル v = 2MO = -(OA + OB) を基底にとり，点 P を座標 (OP・u, OP・v) に写せばよい。 -/
theorem exists_congruence {O A B : Plane} (h : Setting O A B) :
    ∃ φ : Plane ≃ᵃⁱ[ℝ] Plane,
      φ O = 0 ∧ φ A = !₂[-√3 / 2, -1 / 2] ∧ φ B = !₂[√3 / 2, -1 / 2] := by
  have hab := Alt.Vector.inner_eq h
  obtain ⟨hA, hB, _⟩ := h
  rw [C, mem_sphere, dist_eq_norm] at hA hB
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set a := A - O with ha
  set b := B - O with hb
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hA, one_pow]
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hB, one_pow]
  have hba : ⟪b, a⟫ = -1 / 2 := by rw [real_inner_comm, hab]
  set u : Plane := (√3 / 3) • (b - a) with hu
  set v : Plane := -(a + b) with hv
  have huu : ⟪u, u⟫ = 1 := by
    simp only [hu, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      haa, hbb, hab, hba]
    linear_combination (1 / 3) * h3
  have hvv : ⟪v, v⟫ = 1 := by
    simp only [hv, inner_neg_left, inner_neg_right, inner_add_left, inner_add_right, haa, hbb,
      hab, hba]
    norm_num
  have huv : ⟪u, v⟫ = 0 := by
    simp only [hu, hv, real_inner_smul_left, inner_neg_right, inner_add_right, inner_sub_left,
      haa, hbb, hab, hba]
    ring
  have hnu : ‖u‖ = 1 := by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, huu, one_pow]
  have hnv : ‖v‖ = 1 := by
    refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, hvv, one_pow]
  have hon : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hnu, hnv, huv, real_inner_comm u v]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![u, v]) := by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  set e := OrthonormalBasis.mk hon hsp
  have he (P : Plane) (i : Fin 2) : e.repr P i = ⟪![u, v] i, P⟫ := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
  set φ : Plane ≃ᵃⁱ[ℝ] Plane :=
    (AffineIsometryEquiv.vaddConst ℝ O).symm.trans e.repr.toAffineIsometryEquiv
  have hφ (P : Plane) (i : Fin 2) : φ P i = ⟪![u, v] i, P - O⟫ := he (P - O) i
  refine ⟨φ, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp only [hφ, sub_self, inner_zero_right, ← ha, ← hb, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.zero_apply]
  all_goals
    simp only [hu, hv, real_inner_smul_left, inner_neg_left, inner_add_left, inner_sub_left, haa,
      hbb, hab, hba]
    ring

/-- 合同変換 φ で O，A，B，P を写しても AP² + BP² の値は変わらないので，P が C 上を動くときの
AP² + BP² の値の集合は，O，A，B を φ で写した位置で考えたものと同じ。 -/
theorem image_eq (φ : Plane ≃ᵃⁱ[ℝ] Plane) (O A B : Plane) :
    f A B '' C O = f (φ A) (φ B) '' C (φ O) := by
  ext y
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨φ P, ?_, ?_⟩
    · rwa [C, mem_sphere, φ.dist_map]
    · rw [f, f, φ.dist_map, φ.dist_map]
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨φ.symm Q, ?_, ?_⟩
    · rwa [C, mem_sphere, ← φ.dist_map, φ.apply_symm_apply]
    · rw [f, f, ← φ.dist_map A, ← φ.dist_map B, φ.apply_symm_apply]

/-- 原点を中心とする半径 1 の円周上の点は P(cos θ, sin θ) と表せる。 -/
theorem mem_C_zero_iff (P : Plane) : P ∈ C 0 ↔ ∃ θ, P = !₂[cos θ, sin θ] := by
  have hsq (Q : Plane) : dist Q 0 ^ 2 = Q 0 ^ 2 + Q 1 ^ 2 := by
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, PiLp.zero_apply, Real.dist_eq,
      sub_zero, sq_abs]
  rw [C, mem_sphere]
  constructor
  · intro hP
    have h := hsq P
    rw [hP, one_pow] at h
    obtain ⟨θ, hx, hy⟩ := NyushiMath.exists_polar (t := 1) (by rw [← h, one_pow])
    refine ⟨θ, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, hx, one_mul, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, Fin.isValue, hy, one_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
  · rintro ⟨θ, rfl⟩
    refine (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).1 ?_
    rw [hsq]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow]
    exact cos_sq_add_sin_sq θ

/-- A(-√3/2, -1/2)，B(√3/2, -1/2)，P(cos θ, sin θ) のとき，AP² + BP² = 2 sin θ + 4。 -/
theorem f_eq (θ : ℝ) :
    f !₂[-√3 / 2, -1 / 2] !₂[√3 / 2, -1 / 2] !₂[cos θ, sin θ] = 2 * sin θ + 4 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [f, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination (1 / 2) * h3 + 2 * sin_sq_add_cos_sq θ

/-- 別解（座標）：P が円周 C 上を動くとき，AP² + BP² の最大値は 6。 -/
theorem main {O A B : Plane} (h : Setting O A B) : IsGreatest (f A B '' C O) 6 := by
  obtain ⟨φ, hO, hA, hB⟩ := exists_congruence h
  rw [image_eq φ, hO, hA, hB]
  constructor
  · -- θ = π/2 のとき 2 sin θ + 4 = 6
    refine ⟨!₂[cos (π / 2), sin (π / 2)], (mem_C_zero_iff _).2 ⟨_, rfl⟩, ?_⟩
    rw [f_eq, sin_pi_div_two]
    norm_num
  · -- sin θ ≤ 1 より 2 sin θ + 4 ≤ 6
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨θ, rfl⟩ := (mem_C_zero_iff P).1 hP
    rw [f_eq]
    linarith [sin_le_one θ]

end Alt.Coordinate

end NyushiMath.Kyushu.Y2025.Humanities.Problem02
