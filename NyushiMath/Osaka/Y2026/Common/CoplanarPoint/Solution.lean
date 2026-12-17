module

public import Mathlib
import NyushiMath.Lib.Vector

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

/-- 条件をみたす 4 点 O, A, B, C が存在する：O(0, 0, 0)，A(0, 0, 1)，B(1, 0, 0)，
C(1/2, √3/2, 0)。 -/
theorem exists_base : ∃ O A B C : Space, Base O A B C := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hC : ‖!₂[1 / 2, √3 / 2, (0 : ℝ)]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
    linear_combination h3 / 4
  have hA : ‖!₂[0, 0, (1 : ℝ)]‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hB : ‖!₂[1, 0, (0 : ℝ)]‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine ⟨0, !₂[0, 0, 1], !₂[1, 0, 0], !₂[1 / 2, √3 / 2, 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_comm, dist_zero_right, hA]
  · rw [dist_comm, dist_zero_right, hB]
  · rw [dist_comm, dist_zero_right, hC]
  all_goals
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle]
    simp only [vsub_eq_sub, sub_zero, hA, hB, hC]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  · have : inner ℝ !₂[1, 0, (0 : ℝ)] !₂[1 / 2, √3 / 2, 0] / (1 * 1) = cos (π / 3) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
    rw [this, arccos_cos (by positivity) (by linarith [pi_pos])]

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
  obtain ⟨s, u, hP⟩ := NyushiMath.exists_eq_add_of_coplanar hc hi
  simp only [vsub_eq_sub] at hP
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

namespace Alt.Basis

/-- a→，b→，c→ は1次独立（内積の値から）。 -/
theorem linearIndependent_abc {O A B C : Space} (h : Base O A B C) :
    LinearIndependent ℝ ![A - O, B - O, C - O] := by
  obtain ⟨haa, hbb, hcc, hab, hac, hbc⟩ := inner_of_base h
  have hba : inner ℝ (B - O) (A - O) = 0 := by rw [real_inner_comm]; exact hab
  have hca : inner ℝ (C - O) (A - O) = 0 := by rw [real_inner_comm]; exact hac
  have hcb : inner ℝ (C - O) (B - O) = 1 / 2 := by rw [real_inner_comm]; exact hbc
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
  have h1 := congrArg (inner ℝ (A - O)) hg
  have h2 := congrArg (inner ℝ (B - O)) hg
  have h3 := congrArg (inner ℝ (C - O)) hg
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
    haa, hbb, hcc, hab, hac, hbc, hba, hca, hcb] at h1 h2 h3
  intro i
  fin_cases i <;> simp <;> linarith

/-- a→，b→，c→ による表し方はただ1通り。 -/
theorem coeff_unique {O A B C : Space} (h : Base O A B C) {x y z x' y' z' : ℝ}
    (he : x • (A - O) + y • (B - O) + z • (C - O) = x' • (A - O) + y' • (B - O) + z' • (C - O)) :
    x = x' ∧ y = y' ∧ z = z' := by
  have hi := Fintype.linearIndependent_iff.1 (linearIndependent_abc h) ![x - x', y - y', z - z']
    (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_smul]
      rw [← sub_eq_zero] at he
      rw [← he]
      abel)
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2
  exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩

/-- 空間のベクトル OP→ は，実数 x，y，z を用いて OP→ = x a→ + y b→ + z c→ と表せる。 -/
theorem exists_coord {O A B C : Space} (h : Base O A B C) (P : Space) :
    ∃ x y z : ℝ, P - O = x • (A - O) + y • (B - O) + z • (C - O) := by
  have hspan := (linearIndependent_abc h).span_eq_top_of_card_eq_finrank (by simp)
  have hmem : P - O ∈ Submodule.span ℝ (Set.range ![A - O, B - O, C - O]) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  refine ⟨g 0, g 1, g 2, ?_⟩
  rw [← hg, Fin.sum_univ_three]
  simp

/-- OP→ = x a→ + y b→ + z c→ が a→ · OP→ = -1，b→ · OP→ = 1 をみたすならば，x = -1，y + z/2 = 1。 -/
theorem coord_of_inner {x y z : ℝ} {O A B C P : Space} (h : Base O A B C)
    (hP : P - O = x • (A - O) + y • (B - O) + z • (C - O))
    (ha : inner ℝ (A - O) (P - O) = -1) (hb : inner ℝ (B - O) (P - O) = 1) :
    x = -1 ∧ y + z / 2 = 1 := by
  obtain ⟨haa, hbb, -, hab, hac, hbc⟩ := inner_of_base h
  have hba : inner ℝ (B - O) (A - O) = 0 := by rw [real_inner_comm]; exact hab
  rw [hP] at ha hb
  simp only [inner_add_right, real_inner_smul_right, haa, hab, hac, hba, hbb, hbc] at ha hb
  constructor <;> linarith

/-- P が平面 ADE 上にあるので，OP→ = x a→ + y b→ + z c→ = x OA→ + (y/t) OD→ + (z/(2t + 1)) OE→
の係数の和は 1：x + y/t + z/(2t + 1) = 1。 -/
theorem coeff_sum_eq_one {t x y z : ℝ} {O A B C D E P : Space} (h : Base O A B C) (ht : 0 < t)
    (hD : D - O = t • (B - O)) (hE : E - O = (2 * t + 1) • (C - O))
    (hc : Coplanar ℝ ({A, D, E, P} : Set Space))
    (hP : P - O = x • (A - O) + y • (B - O) + z • (C - O)) :
    x + y / t + z / (2 * t + 1) = 1 := by
  have hDA : D - A = t • (B - O) - (A - O) := by rw [← hD]; abel
  have hEA : E - A = (2 * t + 1) • (C - O) - (A - O) := by rw [← hE]; abel
  have hi := linearIndependent_AD_AE (t := t) h
  rw [← hDA, ← hEA] at hi
  obtain ⟨s, u, hPA⟩ := NyushiMath.exists_eq_add_of_coplanar hc hi
  simp only [vsub_eq_sub] at hPA
  have hPO : P - O = (1 - s - u) • (A - O) + (s * t) • (B - O) + (u * (2 * t + 1)) • (C - O) := by
    rw [show P - O = P - A + (A - O) by abel, hPA, hDA, hEA]
    module
  obtain ⟨hx, hy, hz⟩ := coeff_unique h (hP.symm.trans hPO)
  have ht' : t ≠ 0 := ht.ne'
  have ht'' : 2 * t + 1 ≠ 0 := by positivity
  rw [hx, hy, hz, mul_div_cancel_right₀ s ht', mul_div_cancel_right₀ u ht'']
  ring

/-- x = -1，y + z/2 = 1，x + y/t + z/(2t + 1) = 1，t > 0 ならば y = 4t²，z = 2 - 8t²。 -/
theorem coord_eq {t x y z : ℝ} (ht : 0 < t) (hx : x = -1) (hyz : y + z / 2 = 1)
    (hsum : x + y / t + z / (2 * t + 1) = 1) : y = 4 * t ^ 2 ∧ z = 2 - 8 * t ^ 2 := by
  have ht' : t ≠ 0 := ht.ne'
  have ht'' : 2 * t + 1 ≠ 0 := by positivity
  have hz : z = 2 - 2 * y := by linarith
  subst hx hz
  have e : y * (2 * t + 1) + (2 - 2 * y) * t = 2 * t * (2 * t + 1) := by
    field_simp at hsum
    linarith
  have hy : y = 4 * t ^ 2 := by linear_combination e
  exact ⟨hy, by rw [hy]; ring⟩

/-- (1) 別解（基底による表示）：AP→ = -2a→ + 4t² b→ + (2 - 8t²) c→。 -/
theorem part1 {t : ℝ} {O A B C D E P : Space} (h : Setting t O A B C D E P) :
    P - A = (-2 : ℝ) • (A - O) + (4 * t ^ 2) • (B - O) + (2 - 8 * t ^ 2) • (C - O) := by
  obtain ⟨hb, ⟨ht, hD, hE⟩, ha1, hb1, hc⟩ := h
  obtain ⟨x, y, z, hP⟩ := exists_coord hb P
  obtain ⟨hx, hyz⟩ := coord_of_inner hb hP ha1 hb1
  have hsum := coeff_sum_eq_one hb ht hD hE hc hP
  obtain ⟨rfl, rfl⟩ := coord_eq ht hx hyz hsum
  rw [show P - A = (P - O) - (A - O) by abel, hP, hx]
  module

end Alt.Basis

namespace Alt.Orthogonal

/-- AP→ = -2a→ + b→ + (1 - 4t²)(2c→ - b→)。 -/
theorem ap_eq {t : ℝ} {O A B C D E P : Space} (h : Setting t O A B C D E P) :
    P - A = ((-2 : ℝ) • (A - O) + (B - O)) + (1 - 4 * t ^ 2) • ((2 : ℝ) • (C - O) - (B - O)) := by
  rw [CoplanarPoint.part1 h]
  module

/-- a→，b→，2c→ - b→ はどの2つも垂直で，|a→| = |b→| = 1，|2c→ - b→|² = 3。 -/
theorem orthogonal_of_base {O A B C : Space} (h : Base O A B C) :
    inner ℝ (A - O) (B - O) = 0 ∧ inner ℝ (A - O) ((2 : ℝ) • (C - O) - (B - O)) = 0 ∧
      inner ℝ (B - O) ((2 : ℝ) • (C - O) - (B - O)) = 0 ∧
      ‖A - O‖ ^ 2 = 1 ∧ ‖B - O‖ ^ 2 = 1 ∧ ‖(2 : ℝ) • (C - O) - (B - O)‖ ^ 2 = 3 := by
  obtain ⟨haa, hbb, hcc, hab, hac, hbc⟩ := inner_of_base h
  have hcb : inner ℝ (C - O) (B - O) = 1 / 2 := by rw [real_inner_comm]; exact hbc
  refine ⟨hab, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inner_sub_right, real_inner_smul_right, hab, hac]; ring
  · simp only [inner_sub_right, real_inner_smul_right, hbb, hbc]; ring
  · rw [← real_inner_self_eq_norm_sq, haa]
  · rw [← real_inner_self_eq_norm_sq, hbb]
  · rw [← real_inner_self_eq_norm_sq]
    generalize B - O = b at hbb hbc hcb ⊢
    generalize C - O = c at hcc hbc hcb ⊢
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hbb, hcc, hbc, hcb]
    ring

/-- 三平方の定理より |AP→|² = 2² · 1 + 1 + (1 - 4t²)² · 3 = 3(1 - 4t²)² + 5。 -/
theorem norm_sq_AP {t : ℝ} {O A B C D E P : Space} (h : Setting t O A B C D E P) :
    ‖P - A‖ ^ 2 = 3 * (1 - 4 * t ^ 2) ^ 2 + 5 := by
  obtain ⟨hab, hac, hbc, ha, hb, hc⟩ := orthogonal_of_base h.1
  have h1 : inner ℝ ((-2 : ℝ) • (A - O)) (B - O) = 0 := by
    rw [real_inner_smul_left, hab, mul_zero]
  have h2 : inner ℝ ((-2 : ℝ) • (A - O) + (B - O))
      ((1 - 4 * t ^ 2) • ((2 : ℝ) • (C - O) - (B - O))) = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hac,
      hbc]
    ring
  rw [ap_eq h, sq, norm_add_sq_eq_norm_sq_add_norm_sq_real h2,
    norm_add_sq_eq_norm_sq_add_norm_sq_real h1, ← sq, ← sq, ← sq, norm_smul, norm_smul, mul_pow,
    mul_pow, hb, hc, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ha]
  ring

/-- 3(1 - 4t²)² + 5 = 5，t > 0 ならば t = 1/2。 -/
theorem eq_half {t : ℝ} (ht : 0 < t) (h : 3 * (1 - 4 * t ^ 2) ^ 2 + 5 = 5) : t = 1 / 2 := by
  have h1 : (1 - 4 * t ^ 2) ^ 2 = 0 := by linarith
  have h2 : (1 - 2 * t) * (1 + 2 * t) = 0 := by
    linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · linarith

/-- (2) 別解（直交分解）：|AP→| の最小値は √5 で，そのときの t の値は 1/2。 -/
theorem part2 {O A B C : Space} (h : Base O A B C) :
    IsLeast (values2 O A B C) √5 ∧ (∀ t, IsMinimizer2 O A B C t ↔ t = 1 / 2) := by
  have half : ∃ D E P, Setting (1 / 2) O A B C D E P ∧ ‖P - A‖ = √5 := by
    obtain ⟨D, E, P, hs⟩ := exists_setting h (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨D, E, P, hs, ?_⟩
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_AP hs]
    norm_num
  have least : IsLeast (values2 O A B C) √5 := by
    refine ⟨?_, ?_⟩
    · obtain ⟨D, E, P, hs, he⟩ := half
      exact ⟨1 / 2, D, E, P, hs, he⟩
    · rintro d ⟨t, D, E, P, hs, rfl⟩
      rw [Real.sqrt_le_left (norm_nonneg _), norm_sq_AP hs]
      nlinarith [sq_nonneg (1 - 4 * t ^ 2)]
  refine ⟨least, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨D, E, P, hs, hl⟩
    have h5 := norm_sq_AP hs
    rw [hl.unique least, Real.sq_sqrt (by norm_num)] at h5
    exact eq_half hs.2.1.1 h5.symm
  · rintro rfl
    obtain ⟨D, E, P, hs, he⟩ := half
    exact ⟨D, E, P, hs, he ▸ least⟩

end Alt.Orthogonal

end NyushiMath.Osaka.Y2026.Common.CoplanarPoint
