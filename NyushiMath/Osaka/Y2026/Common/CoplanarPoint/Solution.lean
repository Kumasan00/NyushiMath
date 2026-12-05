module

public import Mathlib

/-!
# 同一平面上の点 P と空間ベクトル（大阪大学 2026年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Common/CoplanarPoint/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Common.CoplanarPoint

open EuclideanGeometry Real

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 空間内の 4 点 O, A, B, C で，OA = OB = OC = 1，∠AOB = ∠AOC = 90°，∠BOC = 60°。 -/
def Base (O A B C : Space) : Prop :=
  dist O A = 1 ∧ dist O B = 1 ∧ dist O C = 1 ∧
    ∠ A O B = π / 2 ∧ ∠ A O C = π / 2 ∧ ∠ B O C = π / 3

/-- t は正の実数で，D, E は OD→ = t OB→，OE→ = (2t + 1) OC→ をみたす点。 -/
def IsDE (t : ℝ) (O B C D E : Space) : Prop :=
  0 < t ∧ D - O = t • (B - O) ∧ E - O = (2 * t + 1) • (C - O)

/-- P は OA→ · OP→ = -1，OB→ · OP→ = 1 をみたし，4 点 A, D, E, P は同一平面上にある。 -/
def IsP (O A B D E P : Space) : Prop :=
  inner ℝ (A - O) (P - O) = -1 ∧ inner ℝ (B - O) (P - O) = 1 ∧
    Coplanar ℝ ({A, D, E, P} : Set Space)

/-- 問題の設定：点 O, A, B, C, D, E, P。 -/
def Setting (t : ℝ) (O A B C D E P : Space) : Prop :=
  Base O A B C ∧ IsDE t O B C D E ∧ IsP O A B D E P

/-- OA = OB = OC = 1，∠AOB = ∠AOC = 90°，∠BOC = 60° より，|a→|² = |b→|² = |c→|² = 1，
a→ · b→ = a→ · c→ = 0，b→ · c→ = 1/2。 -/
theorem inner_of_base {O A B C : Space} (h : Base O A B C) :
    inner ℝ (A - O) (A - O) = 1 ∧ inner ℝ (B - O) (B - O) = 1 ∧ inner ℝ (C - O) (C - O) = 1 ∧
      inner ℝ (A - O) (B - O) = 0 ∧ inner ℝ (A - O) (C - O) = 0 ∧
      inner ℝ (B - O) (C - O) = 1 / 2 := by
  obtain ⟨hA, hB, hC, hAB, hAC, hBC⟩ := h
  rw [dist_comm, dist_eq_norm] at hA hB hC
  unfold EuclideanGeometry.angle at hAB hAC hBC
  simp only [vsub_eq_sub] at hAB hAC hBC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, hA]; norm_num
  · rw [real_inner_self_eq_norm_sq, hB]; norm_num
  · rw [real_inner_self_eq_norm_sq, hC]; norm_num
  · exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hAB
  · exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hAC
  · rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, hBC, hB, hC]; simp

/-- AD→ = t b→ - a→ と AE→ = (2t + 1) c→ - a→ は1次独立（A, D, E は同一直線上にない）。 -/
theorem linearIndependent_AD_AE {t : ℝ} {O A B C : Space} (h : Base O A B C) :
    LinearIndependent ℝ ![t • (B - O) - (A - O), (2 * t + 1) • (C - O) - (A - O)] := by
  obtain ⟨haa, hbb, -, hab, hac, hbc⟩ := inner_of_base h
  have hba : inner ℝ (B - O) (A - O) = 0 := by rw [real_inner_comm]; exact hab
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h1 := congrArg (inner ℝ (A - O)) hxy
  have h2 := congrArg (inner ℝ (B - O)) hxy
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right,
    haa, hab, hac, hba, hbb, hbc] at h1 h2
  have hx : x = -y := by linarith
  subst hx
  have hy : y = 0 := by nlinarith
  subst hy
  simp

/-- 4 点 A, D, E, P が同一平面上にあり，AD→, AE→ が1次独立ならば，
AP→ = s AD→ + u AE→ をみたす実数 s, u がある。 -/
theorem exists_eq_add_of_coplanar {A D E P : Space} (hc : Coplanar ℝ ({A, D, E, P} : Set Space))
    (hi : LinearIndependent ℝ ![D - A, E - A]) :
    ∃ s u : ℝ, P - A = s • (D - A) + u • (E - A) := by
  have hle : Submodule.span ℝ {D - A, E - A} ≤ vectorSpan ℝ ({A, D, E, P} : Set Space) := by
    rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hfin := hc.finiteDimensional_vectorSpan
  have h2 : Module.finrank ℝ (Submodule.span ℝ {D - A, E - A}) = 2 := by
    have := finrank_span_eq_card hi
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      ← Set.insert_eq] at this
    simpa using this
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (by rw [h2]; exact coplanar_iff_finrank_le_two.1 hc)
  have hP : P - A ∈ Submodule.span ℝ {D - A, E - A} :=
    heq ▸ vsub_mem_vectorSpan ℝ (by simp) (by simp)
  obtain ⟨s, u, h⟩ := Submodule.mem_span_pair.1 hP
  exact ⟨s, u, h.symm⟩

/-- AP→ = s(t b→ - a→) + u((2t + 1) c→ - a→) が a→ · OP→ = -1，b→ · OP→ = 1 をみたすならば，
s + u = 2，st + u(2t + 1)/2 = 1 より s = 4t，u = 2 - 4t。 -/
theorem coeff_eq {t s u : ℝ} {O A B C P : Space} (h : Base O A B C)
    (hP : P - A = s • (t • (B - O) - (A - O)) + u • ((2 * t + 1) • (C - O) - (A - O)))
    (ha : inner ℝ (A - O) (P - O) = -1) (hb : inner ℝ (B - O) (P - O) = 1) :
    s = 4 * t ∧ u = 2 - 4 * t := by
  obtain ⟨haa, hbb, -, hab, hac, hbc⟩ := inner_of_base h
  have hba : inner ℝ (B - O) (A - O) = 0 := by rw [real_inner_comm]; exact hab
  rw [show P - O = P - A + (A - O) by abel, hP] at ha hb
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
    haa, hab, hac, hba, hbb, hbc] at ha hb
  have e1 : s + u = 2 := by linarith
  have hu : u = 2 - 4 * t := by linear_combination 2 * hb - 2 * t * e1
  exact ⟨by linarith, hu⟩

/-- (1) AP→ = -2a→ + 4t² b→ + (2 - 8t²) c→。 -/
theorem part1 {t : ℝ} {O A B C D E P : Space} (h : Setting t O A B C D E P) :
    P - A = (-2 : ℝ) • (A - O) + (4 * t ^ 2) • (B - O) + (2 - 8 * t ^ 2) • (C - O) := by
  obtain ⟨hb, ⟨_, hD, hE⟩, ha1, hb1, hc⟩ := h
  have hDA : D - A = t • (B - O) - (A - O) := by rw [← hD]; abel
  have hEA : E - A = (2 * t + 1) • (C - O) - (A - O) := by rw [← hE]; abel
  have hi := linearIndependent_AD_AE (t := t) hb
  rw [← hDA, ← hEA] at hi
  obtain ⟨s, u, hP⟩ := exists_eq_add_of_coplanar hc hi
  rw [hDA, hEA] at hP
  obtain ⟨rfl, rfl⟩ := coeff_eq hb hP ha1 hb1
  rw [hP]
  module

/-- |−2a→ + 4t² b→ + (2 − 8t²) c→|² = 48t⁴ − 24t² + 8 = 48(t² − 1/4)² + 5。 -/
theorem norm_sq_eq {t : ℝ} {O A B C : Space} (h : Base O A B C) :
    ‖(-2 : ℝ) • (A - O) + (4 * t ^ 2) • (B - O) + (2 - 8 * t ^ 2) • (C - O)‖ ^ 2 =
      48 * (t ^ 2 - 1 / 4) ^ 2 + 5 := by
  obtain ⟨haa, hbb, hcc, hab, hac, hbc⟩ := inner_of_base h
  have hba : inner ℝ (B - O) (A - O) = 0 := by rw [real_inner_comm]; exact hab
  have hca : inner ℝ (C - O) (A - O) = 0 := by rw [real_inner_comm]; exact hac
  have hcb : inner ℝ (C - O) (B - O) = 1 / 2 := by rw [real_inner_comm]; exact hbc
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    haa, hbb, hcc, hab, hac, hbc, hba, hca, hcb]
  ring

/-- 設定のもとで |AP→|² = 48(t² − 1/4)² + 5。 -/
theorem norm_sq_AP {t : ℝ} {O A B C D E P : Space} (h : Setting t O A B C D E P) :
    ‖P - A‖ ^ 2 = 48 * (t ^ 2 - 1 / 4) ^ 2 + 5 := by
  rw [part1 h, norm_sq_eq h.1]

/-- 各 t > 0 に対して，条件をみたす D, E, P がある（P は OP→ = −a→ + 4t² b→ + (2 − 8t²) c→，
AP→ = 4t AD→ + (2 − 4t) AE→ で定まる点）。 -/
theorem exists_setting {t : ℝ} {O A B C : Space} (h : Base O A B C) (ht : 0 < t) :
    ∃ D E P, Setting t O A B C D E P := by
  obtain ⟨haa, hbb, -, hab, hac, hbc⟩ := inner_of_base h
  have hba : inner ℝ (B - O) (A - O) = 0 := by rw [real_inner_comm]; exact hab
  set D := O + t • (B - O)
  set E := O + (2 * t + 1) • (C - O)
  set P := A + ((4 * t) • (D - A) + (2 - 4 * t) • (E - A))
  have hDA : D - A = t • (B - O) - (A - O) := by simp only [D]; abel
  have hEA : E - A = (2 * t + 1) • (C - O) - (A - O) := by simp only [E]; abel
  have hPO : P - O = (-1 : ℝ) • (A - O) + (4 * t ^ 2) • (B - O) + (2 - 8 * t ^ 2) • (C - O) := by
    rw [show P - O = P - A + (A - O) by abel]
    simp only [P, add_sub_cancel_left, hDA, hEA]
    module
  refine ⟨D, E, P, h, ⟨ht, by simp [D], by simp [E]⟩, ?_, ?_, ?_⟩
  · rw [hPO]
    simp only [inner_add_right, real_inner_smul_right, haa, hab, hac]
    ring
  · rw [hPO]
    simp only [inner_add_right, real_inner_smul_right, hba, hbb, hbc]
    ring
  · have hmem : P ∈ affineSpan ℝ ({A, D, E} : Set Space) := by
      rw [show P = ((4 * t) • (D - A) + (2 - 4 * t) • (E - A)) +ᵥ A by
        simp only [P, vadd_eq_add]; abel]
      refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
      rw [direction_affineSpan]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
        (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
    rw [show ({A, D, E, P} : Set Space) = insert P {A, D, E} by ext; simp; tauto,
      coplanar_insert_iff_of_mem_affineSpan hmem]
    exact coplanar_triple ℝ A D E

/-- t = 1/2 のとき，条件をみたす D, E, P で |AP→| = √5 となるものがある。 -/
theorem exists_setting_half {O A B C : Space} (h : Base O A B C) :
    ∃ D E P, Setting (1 / 2) O A B C D E P ∧ ‖P - A‖ = √5 := by
  obtain ⟨D, E, P, hs⟩ := exists_setting h (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨D, E, P, hs, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_AP hs]
  norm_num

/-- 48(t² − 1/4)² + 5 = 5，t > 0 ならば t = 1/2。 -/
theorem eq_half {t : ℝ} (ht : 0 < t) (h : 48 * (t ^ 2 - 1 / 4) ^ 2 + 5 = 5) : t = 1 / 2 := by
  have h1 : (t ^ 2 - 1 / 4) ^ 2 = 0 := by linarith
  have h2 : (t - 1 / 2) * (t + 1 / 2) = 0 := by
    linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

/-- (2) の対象：O, A, B, C を固定して t > 0 の範囲を動かすときの |AP→| の値全体。 -/
def values2 (O A B C : Space) : Set ℝ :=
  {d | ∃ t D E P, Setting t O A B C D E P ∧ ‖P - A‖ = d}

/-- (2) の対象：O, A, B, C を固定したとき，t で |AP→| が最小となる。 -/
def IsMinimizer2 (O A B C : Space) (t : ℝ) : Prop :=
  ∃ D E P, Setting t O A B C D E P ∧ IsLeast (values2 O A B C) ‖P - A‖

/-- (2) |AP→| の最小値は √5 で，そのときの t の値は 1/2。 -/
theorem part2 {O A B C : Space} (h : Base O A B C) :
    IsLeast (values2 O A B C) √5 ∧ (∀ t, IsMinimizer2 O A B C t ↔ t = 1 / 2) := by
  have least : IsLeast (values2 O A B C) √5 := by
    refine ⟨?_, ?_⟩
    · obtain ⟨D, E, P, hs, he⟩ := exists_setting_half h
      exact ⟨1 / 2, D, E, P, hs, he⟩
    · rintro d ⟨t, D, E, P, hs, rfl⟩
      rw [Real.sqrt_le_left (norm_nonneg _), norm_sq_AP hs]
      nlinarith [sq_nonneg (t ^ 2 - 1 / 4)]
  refine ⟨least, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨D, E, P, hs, hl⟩
    have h5 := norm_sq_AP hs
    rw [hl.unique least, Real.sq_sqrt (by norm_num)] at h5
    exact eq_half hs.2.1.1 h5.symm
  · rintro rfl
    obtain ⟨D, E, P, hs, he⟩ := exists_setting_half h
    exact ⟨D, E, P, hs, he ▸ least⟩

end NyushiMath.Osaka.Y2026.Common.CoplanarPoint
