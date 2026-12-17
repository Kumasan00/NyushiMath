module

public import Mathlib

/-!
# 東北大学 2026年度入試 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem06

open EuclideanGeometry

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

/-- 問題の設定をみたす点が存在する：O(0, 0, 0)，A(1, 0, 0)，P(3, 0, 0)，B(2, 1, 0)，
C = Q(6/5, 3/5, 0)，D(2, -1, 0)。5 点 A，B，C，D，P は中心 (2, 0, 0)，半径 1 の球面上にあり，
a = 3，b = 3/5。 -/
theorem exists_setting : ∃ A B C D O P Q : Space, Setting A B C D O P Q := by
  refine ⟨!₂[1, 0, 0], !₂[2, 1, 0], !₂[6 / 5, 3 / 5, 0], !₂[2, -1, 0], 0, !₂[3, 0, 0],
    !₂[6 / 5, 3 / 5, 0], ?_, ⟨!₂[2, 0, 0], 1, ?_⟩, left_mem_affineSpan_pair ℝ _ _,
    ⟨3, 3 / 5, ?_, ?_, ?_⟩⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    and_intros <;>
    · intro h
      have h0 := congrArg (fun X : Space ↦ X 0) h
      have h1 := congrArg (fun X : Space ↦ X 1) h
      norm_num at *
  · rintro X (rfl | rfl | rfl | rfl | rfl) <;>
      simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs] <;> norm_num
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> norm_num
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num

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

/-- 直線 OA に適用：A，P が中心 K，半径 R の球面（または円）上にあり，OP→ = a OA→，a ≠ 1 ならば，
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

/-- 直線 OB に適用：B が中心 K，半径 R の球面（または円）上にあり，OQ→ = b OB→，
b|OB→|² = |OK→|² - R² ならば，Q も同じ球面（円）上にある。 -/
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

/-- 球面上の相異なる 3 点 A，B，P は同一直線上にない（平面 α を定める）。 -/
theorem affineIndependent_of_setting {A B C D O P Q : Space} (h : Setting A B C D O P Q) :
    AffineIndependent ℝ ![A, B, P] := by
  obtain ⟨hnd, hS, -⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  exact hS.affineIndependent_of_mem_of_ne (by simp) (by simp) (by simp)
    hnd.1.1 hnd.1.2.2.2.2 hnd.2.1.2.2.2

/-- 平面 α は空でない（A を含む）。 -/
instance nonempty_α (A B P : Space) : Nonempty (α A B P) :=
  ⟨⟨A, subset_affineSpan ℝ _ (by simp)⟩⟩

/-- 三角形 ABP の頂点の集合は {A, B, P}。 -/
theorem range_points {A B P : Space} (hind : AffineIndependent ℝ ![A, B, P]) :
    Set.range (⟨![A, B, P], hind⟩ : Affine.Triangle ℝ Space).points = {A, B, P} := by
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]

/-- A，B，P から等距離にある点 Z から平面 α に下ろした垂線の足は，三角形 ABP の外心。 -/
theorem orthogonalProjection_eq_circumcenter {A B P Z : Space}
    (hind : AffineIndependent ℝ ![A, B, P]) {r : ℝ} (hA : dist A Z = r) (hB : dist B Z = r)
    (hP : dist P Z = r) :
    (orthogonalProjection (α A B P) Z : Space) =
      (⟨![A, B, P], hind⟩ : Affine.Triangle ℝ Space).circumcenter := by
  set t : Affine.Triangle ℝ Space := ⟨![A, B, P], hind⟩
  set H : Space := (orthogonalProjection (α A B P) Z : Space)
  have key : ∀ X ∈ ({A, B, P} : Set Space), dist X Z = r → dist X H ^ 2 = r ^ 2 - dist Z H ^ 2 :=
    fun X hX hXZ ↦ by
      have hXα : X ∈ α A B P := subset_affineSpan ℝ _ hX
      have := dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq Z hXα
      rw [hXZ] at this
      simp only [sq]
      linarith
  refine t.eq_circumcenter_of_dist_eq (r := dist A H) ?_ ?_
  · rw [range_points]
    exact (orthogonalProjection (α A B P) Z).property
  · have hA' := key A (by simp) hA
    have hB' := key B (by simp) hB
    have hP' := key P (by simp) hP
    intro i
    fin_cases i
    · rfl
    · exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (hB'.trans hA'.symm)
    · exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (hP'.trans hA'.symm)

/-- 方べきの定理の逆：OP→ = a OA→，OQ→ = b OB→，a|OA→|² = b|OB→|²（OA→・OP→ = OB→・OQ→）で，
Q が平面 α 上にあれば，4 点 A，B，P，Q は同一円周上にある。 -/
theorem concyclic_of_power {A B O P Q : Space} {a b : ℝ} (hind : AffineIndependent ℝ ![A, B, P])
    (hP : P - O = a • (A - O)) (hQ : Q - O = b • (B - O))
    (hab : a * ‖A - O‖ ^ 2 = b * ‖B - O‖ ^ 2) (ha : a ≠ 1) (hQα : Q ∈ α A B P) :
    Concyclic ({A, B, P, Q} : Set Space) := by
  set t : Affine.Triangle ℝ Space := ⟨![A, B, P], hind⟩
  have h : ∀ i, ‖t.points i - t.circumcenter‖ ^ 2 = t.circumradius ^ 2 := fun i ↦ by
    rw [← dist_eq_norm, t.dist_circumcenter_eq_circumradius i]
  -- 三角形 ABP の外接円に関する点 O の方べき
  have hpow := power_eq hP ha (h 0) (h 2)
  rw [hab] at hpow
  have hQc := mem_sphere_of_power hQ hpow (h 1)
  refine ⟨⟨t.circumcenter, t.circumradius, ?_⟩, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro X (rfl | rfl | rfl | rfl)
    · exact t.dist_circumcenter_eq_circumradius 0
    · exact t.dist_circumcenter_eq_circumradius 1
    · exact t.dist_circumcenter_eq_circumradius 2
    · rw [dist_eq_norm]
      exact (pow_left_inj₀ (norm_nonneg _) t.circumradius_nonneg two_ne_zero).1 hQc
  · have e : ({A, B, P, Q} : Set Space) = {Q, A, B, P} := by
      rw [Set.pair_comm P Q, Set.insert_comm B Q, Set.insert_comm A Q]
    rw [e, coplanar_insert_iff_of_mem_affineSpan hQα]
    exact coplanar_triple ℝ A B P

/-- 平面 α と球面 S（中心 K，半径 R）の交わりは A，B，P を通る円：α 上の点 X について，
A，B，P，X が同一円周上にあれば X は S 上にある。 -/
theorem mem_sphere_of_concyclic {A B P X K : Space} {R : ℝ}
    (hind : AffineIndependent ℝ ![A, B, P]) (hA : dist A K = R) (hB : dist B K = R)
    (hP : dist P K = R) (hXα : X ∈ α A B P) (hc : Concyclic ({A, B, P, X} : Set Space)) :
    ‖X - K‖ ^ 2 = R ^ 2 := by
  obtain ⟨⟨K₁, r₁, h₁⟩, -⟩ := hc
  set c := (⟨![A, B, P], hind⟩ : Affine.Triangle ℝ Space).circumcenter
  have hAα : A ∈ α A B P := subset_affineSpan ℝ _ (by simp)
  -- 三平方の定理：α 上の点 Y と点 Z について，Z から α に下ろした垂線の足が c ならば
  -- YZ² = Yc² + Zc²。
  have pyth : ∀ Y ∈ α A B P, ∀ Z : Space, (orthogonalProjection (α A B P) Z : Space) = c →
      dist Y Z ^ 2 = dist Y c ^ 2 + dist Z c ^ 2 := fun Y hY Z hZ ↦ by
    have := dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq Z hY
    rw [hZ] at this
    simpa only [sq] using this
  have hK := orthogonalProjection_eq_circumcenter hind hA hB hP
  have hK₁ := orthogonalProjection_eq_circumcenter hind (h₁ A (by simp)) (h₁ B (by simp))
    (h₁ P (by simp))
  have e₁ := pyth X hXα K₁ hK₁
  have e₂ := pyth A hAα K₁ hK₁
  have e₃ := pyth X hXα K hK
  have e₄ := pyth A hAα K hK
  rw [h₁ X (by simp)] at e₁
  rw [h₁ A (by simp)] at e₂
  rw [← dist_eq_norm, e₃, ← hA, e₄]
  linarith

/-- (2) 点 Q は点 C または点 D に等しい。 -/
theorem part2 {A B C D O P Q : Space} (h : Setting A B C D O P Q) : Q = C ∨ Q = D := by
  have hind := affineIndependent_of_setting h
  have hQα := part1 h
  obtain ⟨hnd, ⟨K, R, hS⟩, hQ, a, b, hP, hQO, hab⟩ := h
  obtain ⟨hAP, hCD⟩ := ne_of_nodup hnd
  have hc := concyclic_of_power hind hP hQO hab (ne_one hP hAP) hQα
  have hQK := mem_sphere_of_concyclic hind (hS A (by simp)) (hS B (by simp)) (hS P (by simp))
    hQα hc
  have hK : ∀ X ∈ ({A, B, C, D, P} : Set Space), ‖X - K‖ ^ 2 = R ^ 2 := fun X hX ↦ by
    rw [← dist_eq_norm, hS X hX]
  exact eq_or_eq_of_mem_line hCD hQ (hK C (by simp)) (hK D (by simp)) hQK

namespace Alt.SpherePower

/-- (2) 別解（球面に関する点 O の方べき）：点 Q は点 C または点 D に等しい。 -/
theorem part2 {A B C D O P Q : Space} (h : Setting A B C D O P Q) : Q = C ∨ Q = D := by
  obtain ⟨hnd, ⟨K, R, hS⟩, hQ, a, b, hP, hQO, hab⟩ := h
  obtain ⟨hAP, hCD⟩ := ne_of_nodup hnd
  have hK : ∀ X ∈ ({A, B, C, D, P} : Set Space), ‖X - K‖ ^ 2 = R ^ 2 := fun X hX ↦ by
    rw [← dist_eq_norm, hS X hX]
  have hpow := power_eq hP (ne_one hP hAP) (hK A (by simp)) (hK P (by simp))
  rw [hab] at hpow
  exact eq_or_eq_of_mem_line hCD hQ (hK C (by simp)) (hK D (by simp))
    (mem_sphere_of_power hQO hpow (hK B (by simp)))

end Alt.SpherePower

end NyushiMath.Tohoku.Y2026.Science.Problem06
