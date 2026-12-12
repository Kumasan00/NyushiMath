module

public import Mathlib

/-!
# 東北大学 2026年度入試 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem06

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- ある実数 a，b に対し OP→ = a OA→，OQ→ = b OB→，a|OA→|² = b|OB→|²。 -/
def VecCond (A B O P Q : Space) : Prop :=
  ∃ a b : ℝ, P - O = a • (A - O) ∧ Q - O = b • (B - O) ∧ a * ‖A - O‖ ^ 2 = b * ‖B - O‖ ^ 2

/-- 問題の設定：6 点 A，B，C，D，O，P は相異なり，5 点 A，B，C，D，P はある球面上にあり，
点 Q は直線 CD 上にあり，ある実数 a，b に対しベクトルの条件が成り立つ。 -/
def Setting (A B C D O P Q : Space) : Prop :=
  [A, B, C, D, O, P].Nodup ∧ EuclideanGeometry.Cospherical ({A, B, C, D, P} : Set Space) ∧
    Q ∈ line[ℝ, C, D] ∧ VecCond A B O P Q

/-- 平面 α：3 点 A，B，P が定める平面。 -/
noncomputable def α (A B P : Space) : AffineSubspace ℝ Space := affineSpan ℝ {A, B, P}

/-- 6 点 A，B，C，D，O，P が相異なることから，A ≠ P かつ C ≠ D。 -/
theorem ne_of_nodup {A B C D O P : Space} (h : [A, B, C, D, O, P].Nodup) : A ≠ P ∧ C ≠ D := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.2.2.2.2, h.2.2.1.1⟩

/-- OP→ = a OA→ で P ≠ A ならば a ≠ 1。 -/
theorem ne_one {A O P : Space} {a : ℝ} (hP : P - O = a • (A - O)) (hAP : A ≠ P) : a ≠ 1 := by
  rintro rfl
  rw [one_smul, sub_left_inj] at hP
  exact hAP hP.symm

/-- O は直線 AP 上にあるので，平面 α 上にある。 -/
theorem mem_α_of_eq_smul {A B O P : Space} {a : ℝ} (hP : P - O = a • (A - O)) (ha : a ≠ 1) :
    O ∈ α A B P := by
  have hA : A ∈ α A B P := subset_affineSpan ℝ _ (by simp)
  have hP' : P ∈ α A B P := subset_affineSpan ℝ _ (by simp)
  have ha' : a - 1 ≠ 0 := sub_ne_zero.2 ha
  have hO : O = (a - 1)⁻¹ • (A -ᵥ P) +ᵥ A := by
    rw [vsub_eq_sub, vadd_eq_add]
    have : A - P = (a - 1) • (O - A) := by
      rw [eq_add_of_sub_eq hP]
      module
    rw [this, smul_smul, inv_mul_cancel₀ ha', one_smul, sub_add_cancel]
  rw [hO]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hA hP')) hA

/-- 直線上の点と中心との距離の2乗は媒介変数 t の2次式：|t u→ + w→|² = |u→|² t² + 2 (u→・w→) t + |w→|²。 -/
theorem norm_smul_add_sq (t : ℝ) (u w : Space) :
    ‖t • u + w‖ ^ 2 = ‖u‖ ^ 2 * t ^ 2 + 2 * inner ℝ u w * t + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [conj_trivial]
  ring

/-- 直線 OA に適用：A，P が球面（中心 K，半径 R）上にあり，OP→ = a OA→，a ≠ 1 ならば，
a|OA→|² = |OK→|² - R²（点 O の方べき）。 -/
theorem power_eq {A O P K : Space} {a R : ℝ} (hP : P - O = a • (A - O)) (ha : a ≠ 1)
    (hA : ‖A - K‖ ^ 2 = R ^ 2) (hPK : ‖P - K‖ ^ 2 = R ^ 2) :
    a * ‖A - O‖ ^ 2 = ‖O - K‖ ^ 2 - R ^ 2 := by
  have e₁ : A - K = (1 : ℝ) • (A - O) + (O - K) := by module
  have e₂ : P - K = a • (A - O) + (O - K) := by rw [← hP]; abel
  rw [e₁, norm_smul_add_sq] at hA
  rw [e₂, norm_smul_add_sq] at hPK
  have h : (a - 1) * (‖A - O‖ ^ 2 * (a + 1) + 2 * inner ℝ (A - O) (O - K)) = 0 := by
    linear_combination hPK - hA
  have h' := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 ha)
  linear_combination h' - hA

/-- 直線 OB に適用：B が球面上にあり，OQ→ = b OB→，b|OB→|² = |OK→|² - R² ならば，
Q も球面上にある。 -/
theorem mem_sphere_of_power {B O Q K : Space} {b R : ℝ} (hQ : Q - O = b • (B - O))
    (hpow : b * ‖B - O‖ ^ 2 = ‖O - K‖ ^ 2 - R ^ 2) (hB : ‖B - K‖ ^ 2 = R ^ 2) :
    ‖Q - K‖ ^ 2 = R ^ 2 := by
  have e₁ : B - K = (1 : ℝ) • (B - O) + (O - K) := by module
  have e₂ : Q - K = b • (B - O) + (O - K) := by rw [← hQ]; abel
  rw [e₁, norm_smul_add_sq] at hB
  rw [e₂, norm_smul_add_sq]
  linear_combination b * hB + (b - 1) * hpow

/-- 直線 CD と球面の共有点は C と D だけ。 -/
theorem eq_or_eq_of_mem_line {C D Q K : Space} {R : ℝ} (hCD : C ≠ D) (hQ : Q ∈ line[ℝ, C, D])
    (hC : ‖C - K‖ ^ 2 = R ^ 2) (hD : ‖D - K‖ ^ 2 = R ^ 2) (hQK : ‖Q - K‖ ^ 2 = R ^ 2) :
    Q = C ∨ Q = D := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQ
  have e₁ : D - K = (1 : ℝ) • (D - C) + (C - K) := by module
  have e₂ : AffineMap.lineMap C D t - K = t • (D - C) + (C - K) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    abel
  rw [e₁, norm_smul_add_sq] at hD
  rw [e₂, norm_smul_add_sq] at hQK
  have hv : ‖D - C‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hCD.symm))
  have h : ‖D - C‖ ^ 2 * (t * (t - 1)) = 0 := by linear_combination hQK - t * hD + (t - 1) * hC
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hv) with ht | ht
  · left
    rw [ht, AffineMap.lineMap_apply_zero]
  · right
    rw [sub_eq_zero.1 ht, AffineMap.lineMap_apply_one]

/-- (1) 点 Q は 3 点 A，B，P が定める平面 α 上にある。 -/
theorem part1 {A B C D O P Q : Space} (h : Setting A B C D O P Q) : Q ∈ α A B P := by
  obtain ⟨hnd, -, -, a, b, hP, hQ, -⟩ := h
  have hO := mem_α_of_eq_smul (B := B) hP (ne_one hP (ne_of_nodup hnd).1)
  have hB : B ∈ α A B P := subset_affineSpan ℝ _ (by simp)
  have hQ' : Q = b • (B -ᵥ O) +ᵥ O := by
    rw [vsub_eq_sub, vadd_eq_add, ← hQ, sub_add_cancel]
  rw [hQ']
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hB hO)) hO

/-- (2) 点 Q は点 C または点 D に等しい。 -/
theorem part2 {A B C D O P Q : Space} (h : Setting A B C D O P Q) : Q = C ∨ Q = D := by
  obtain ⟨hnd, ⟨K, R, hS⟩, hQ, a, b, hP, hQO, hab⟩ := h
  obtain ⟨hAP, hCD⟩ := ne_of_nodup hnd
  have hK : ∀ X ∈ ({A, B, C, D, P} : Set Space), ‖X - K‖ ^ 2 = R ^ 2 := fun X hX ↦ by
    rw [← dist_eq_norm, hS X hX]
  have hpow := power_eq hP (ne_one hP hAP) (hK A (by simp)) (hK P (by simp))
  rw [hab] at hpow
  exact eq_or_eq_of_mem_line hCD hQ (hK C (by simp)) (hK D (by simp))
    (mem_sphere_of_power hQO hpow (hK B (by simp)))

end NyushiMath.Tohoku.Y2026.Science.Problem06
