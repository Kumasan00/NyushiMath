module

public import Mathlib

/-!
# 三角形 OAB と垂線の足（大阪大学 2025年度入試 理系・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Common/PerpendicularFoot/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Common.PerpendicularFoot

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 平面上の三角形 OAB で，∠AOB は鋭角，OA = 3，OB = t。 -/
def Triangle (t : ℝ) (O A B : Plane) : Prop :=
  AffineIndependent ℝ ![O, A, B] ∧ ∠ A O B < π / 2 ∧ dist O A = 3 ∧ dist O B = t

/-- C は点 A から直線 OB に下ろした垂線と直線 OB の交点で，OC = 1。 -/
def IsC (O A B C : Plane) : Prop :=
  C ∈ line[ℝ, O, B] ∧ inner ℝ (C - A) (B - O) = 0 ∧ dist O C = 1

/-- P は線分 AB を 2 : 1 に内分する点。 -/
def IsP (A B P : Plane) : Prop := P = AffineMap.lineMap A B (2 / 3 : ℝ)

/-- R は点 A から直線 OP に下ろした垂線と直線 OB の交点。 -/
def IsR (O A B P R : Plane) : Prop :=
  R ∈ line[ℝ, O, B] ∧ inner ℝ (R - A) (P - O) = 0

/-- 問題の設定：三角形 OAB と点 C, P, R。 -/
def Setting (t : ℝ) (O A B C P R : Plane) : Prop :=
  Triangle t O A B ∧ IsC O A B C ∧ IsP A B P ∧ IsR O A B P R

/-- 三角形なので O ≠ B であり，OB = t > 0。 -/
theorem pos_of_triangle {t : ℝ} {O A B : Plane} (h : Triangle t O A B) : 0 < t := by
  obtain ⟨hind, -, -, hB⟩ := h
  have hOB : O ≠ B := by
    simpa using hind.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  rw [← hB]
  exact dist_pos.2 hOB

/-- ∠AOB が鋭角なので OA→ · OB→ > 0。 -/
theorem inner_pos_of_triangle {t : ℝ} {O A B : Plane} (h : Triangle t O A B) :
    0 < inner ℝ (A - O) (B - O) :=
  not_le.1 fun h' ↦ (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.1 h').not_gt h.2.1

/-- 直線 OB 上の点 X は，実数 s を用いて OX→ = s OB→ と表せる。 -/
theorem exists_smul_of_mem_line {O B X : Plane} (h : X ∈ line[ℝ, O, B]) :
    ∃ s : ℝ, X - O = s • (B - O) := by
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  exact ⟨s, by rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_right]⟩

/-- OC→ = s OB→ で AC ⊥ OB ならば，OA→ · OB→ = s|OB→|²。 -/
theorem inner_eq_of_perp {O A B C : Plane} {s : ℝ} (hs : C - O = s • (B - O))
    (h : inner ℝ (C - A) (B - O) = 0) : inner ℝ (A - O) (B - O) = s * ‖B - O‖ ^ 2 := by
  have : C - A = s • (B - O) - (A - O) := by rw [← hs]; abel
  rw [this, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  linarith

/-- (1) OA→ · OB→ = t。 -/
theorem part1 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    inner ℝ (A - O) (B - O) = t := by
  obtain ⟨hT, ⟨hCl, hCi, hCd⟩, -, -⟩ := h
  have ht := pos_of_triangle hT
  have hpos := inner_pos_of_triangle hT
  have hb : ‖B - O‖ = t := by rw [← dist_eq_norm', hT.2.2.2]
  obtain ⟨s, hs⟩ := exists_smul_of_mem_line hCl
  have h1 := inner_eq_of_perp hs hCi
  rw [hb] at h1
  have h2 : |s| * t = 1 := by
    rw [dist_eq_norm', hs, norm_smul, Real.norm_eq_abs, hb] at hCd
    exact hCd
  have hs0 : 0 < s := pos_of_mul_pos_left (h1 ▸ hpos) (by positivity)
  rw [abs_of_pos hs0] at h2
  rw [h1]
  linear_combination t * h2

/-- P は AB を 2 : 1 に内分するので，OP→ = (1/3)OA→ + (2/3)OB→。 -/
theorem sub_eq_of_isP {O A B P : Plane} (h : IsP A B P) :
    P - O = (1 / 3 : ℝ) • (A - O) + (2 / 3 : ℝ) • (B - O) := by
  rw [h, AffineMap.lineMap_apply_module]
  module

/-- OR→ = r OB→ とおくと，AR→ · OP→ = {(2t + 1)tr - (2t + 9)}/3。 -/
theorem inner_AR_OP {t r : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R)
    (hr : R - O = r • (B - O)) :
    inner ℝ (R - A) (P - O) = ((2 * t + 1) * t * r - (2 * t + 9)) / 3 := by
  have hab := part1 h
  obtain ⟨hT, -, hP, -⟩ := h
  have ha : ‖A - O‖ = 3 := by rw [← dist_eq_norm', hT.2.2.1]
  have hb : ‖B - O‖ = t := by rw [← dist_eq_norm', hT.2.2.2]
  have : R - A = r • (B - O) - (A - O) := by rw [← hr]; abel
  rw [this, sub_eq_of_isP hP]
  generalize A - O = a at *
  generalize B - O = b at *
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm a b, hab, ha, hb]
  ring

/-- AR ⊥ OP より OR→ = (2t + 9)/(t(2t + 1)) OB→。 -/
theorem sub_eq_of_setting {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    R - O = ((2 * t + 9) / (t * (2 * t + 1))) • (B - O) := by
  have ht := pos_of_triangle h.1
  obtain ⟨r, hr⟩ := exists_smul_of_mem_line h.2.2.2.1
  have h0 := h.2.2.2.2
  rw [inner_AR_OP h hr] at h0
  rw [hr]
  congr 1
  field_simp
  linarith

/-- (2) OR = (2t + 9)/(2t + 1)。 -/
theorem part2 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    dist O R = (2 * t + 9) / (2 * t + 1) := by
  have ht := pos_of_triangle h.1
  have hb : ‖B - O‖ = t := by rw [← dist_eq_norm', h.1.2.2.2]
  rw [dist_eq_norm', sub_eq_of_setting h, norm_smul, Real.norm_eq_abs, hb,
    abs_of_pos (by positivity)]
  field_simp

/-- OX→ = r OB→（B ≠ O）のとき，X が線分 MB 上にある ⟺ 1/2 ≤ r ≤ 1（OM ≤ OX ≤ OB）。 -/
theorem mem_segment_iff {O B X : Plane} {r : ℝ} (hOB : B ≠ O) (hr : X - O = r • (B - O)) :
    X ∈ segment ℝ (midpoint ℝ O B) B ↔ r ∈ Set.Icc (1 / 2) 1 := by
  have hX : X = O + r • (B - O) := by rw [← hr]; abel
  have hinj : ∀ u v : ℝ, u • (B - O) = v • (B - O) → u = v :=
    fun u v h ↦ smul_left_injective ℝ (sub_ne_zero.2 hOB) h
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, hθ⟩
    have : r = (1 + θ) / 2 := by
      apply hinj
      rw [← hr, ← hθ, AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]
      module
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨2 * r - 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hX, AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]
    module

/-- t > 0 のとき，(2t + 9)/(t(2t + 1)) ≤ 1 ⟺ 2t² - t - 9 ≥ 0 ⟺ t ≥ (1 + √73)/4。 -/
theorem le_one_iff {t : ℝ} (ht : 0 < t) :
    (2 * t + 9) / (t * (2 * t + 1)) ≤ 1 ↔ (1 + √73) / 4 ≤ t := by
  have h73 : √73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ √73 := Real.sqrt_nonneg _
  have hβ : 0 < t - (1 - √73) / 4 := by nlinarith
  rw [div_le_one (by positivity)]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hc) hβ]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hβ.le]

/-- t > 0 のとき，1/2 ≤ (2t + 9)/(t(2t + 1)) ⟺ 2t² - 3t - 18 ≤ 0 ⟺ t ≤ (3 + 3√17)/4。 -/
theorem half_le_iff {t : ℝ} (ht : 0 < t) :
    1 / 2 ≤ (2 * t + 9) / (t * (2 * t + 1)) ↔ t ≤ (3 + 3 * √17) / 4 := by
  have h17 : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ √17 := Real.sqrt_nonneg _
  have hδ : 0 < t - (3 - 3 * √17) / 4 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hc) hδ]
  · intro h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hδ.le]

/-- t > 0 ならば，O(0, 0)，A(1, 2√2)，B(t, 0) とすると条件を満たす三角形 OAB と
点 C, P, R が存在する。 -/
theorem exists_setting {t : ℝ} (ht : 0 < t) : ∃ O A B C P R : Plane, Setting t O A B C P R := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : 0 < √2 := by positivity
  refine ⟨0, !₂[1, 2 * √2], !₂[t, 0], !₂[1, 0],
    AffineMap.lineMap !₂[1, 2 * √2] !₂[t, 0] (2 / 3 : ℝ), !₂[(2 * t + 9) / (2 * t + 1), 0],
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := 0) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r₁, e₁⟩ := hv !₂[1, 2 * √2] (by simp)
    obtain ⟨r₂, e₂⟩ := hv !₂[t, 0] (by simp)
    have e₁₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₁
    have e₂₀ := congrArg (fun p : Plane ↦ p.ofLp 0) e₂
    have e₂₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₂
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, vadd_eq_add, add_zero,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, zero_eq_mul] at e₁₁ e₂₀ e₂₁
    rcases e₂₁ with h | h
    · rw [h, zero_mul] at e₂₀
      exact ht.ne' e₂₀
    · rw [h, mul_zero] at e₁₁
      linarith
  · rw [EuclideanGeometry.angle]
    refine lt_of_not_ge fun h' ↦
      (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.2 h').not_gt ?_
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct] using ht
  · rw [EuclideanSpace.dist_eq]
    simp only [PiLp.zero_apply, dist_zero, norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, one_pow, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show 1 + (2 * √2) ^ 2 = (3 : ℝ) ^ 2 by linear_combination 4 * h2]
    exact Real.sqrt_sq (by norm_num)
  · rw [EuclideanSpace.dist_eq]
    simp only [PiLp.zero_apply, dist_zero, norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq ht.le
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨1 / t, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i <;> simp
    field_simp
  · simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  · rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two]
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(2 * t + 9) / (2 * t + 1) / t, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i <;> simp
    field_simp
  · simp only [AffineMap.lineMap_apply_module, sub_zero, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Matrix.sub_cons,
      Matrix.head_cons, Matrix.tail_cons, zero_sub, sub_self, Matrix.zero_empty, Pi.star_apply,
      star_trivial, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, mul_neg]
    rw [show (1 - 2 / 3 : ℝ) * (2 * √2) * (2 * √2) = 8 / 3 by linear_combination (4 / 3) * h2]
    field_simp
    ring

/-- (3) 点 R が線分 OB の中点 M と B を結ぶ線分 MB 上にあるような t の範囲は
(1 + √73)/4 ≤ t ≤ (3 + 3√17)/4。 -/
theorem part3 (t : ℝ) :
    (∃ O A B C P R : Plane, Setting t O A B C P R ∧ R ∈ segment ℝ (midpoint ℝ O B) B) ↔
      t ∈ Set.Icc ((1 + √73) / 4) ((3 + 3 * √17) / 4) := by
  have hOB : ∀ {O A B C P R : Plane}, Setting t O A B C P R → B ≠ O := fun h e ↦ by
    have hd := h.1.2.2.2
    rw [e, dist_self] at hd
    exact (pos_of_triangle h.1).ne hd
  constructor
  · rintro ⟨O, A, B, C, P, R, h, hR⟩
    have ht := pos_of_triangle h.1
    rw [mem_segment_iff (hOB h) (sub_eq_of_setting h)] at hR
    exact ⟨(le_one_iff ht).1 hR.2, (half_le_iff ht).1 hR.1⟩
  · rintro ⟨h₁, h₂⟩
    have ht : 0 < t := lt_of_lt_of_le (by positivity) h₁
    obtain ⟨O, A, B, C, P, R, h⟩ := exists_setting ht
    exact ⟨O, A, B, C, P, R, h, (mem_segment_iff (hOB h) (sub_eq_of_setting h)).2
      ⟨(half_le_iff ht).2 h₂, (le_one_iff ht).2 h₁⟩⟩

namespace Alt.Cosine

/-- AC ⊥ OB で A ≠ C，O ≠ C（OC = 1）なので ∠ACO = 90°。 -/
theorem angle_ACO {O A B C : Plane} (h : IsC O A B C) (hAC : A ≠ C) : ∠ A C O = π / 2 := by
  obtain ⟨s, hs⟩ := exists_smul_of_mem_line h.1
  have hOC : O ≠ C := fun e ↦ by
    have hd := h.2.2
    rw [e, dist_self] at hd
    exact zero_ne_one hd
  have hinner : inner ℝ (A - C) (O - C) = 0 := by
    rw [show O - C = -s • (B - O) by rw [neg_smul, ← hs]; abel, real_inner_smul_right,
      show A - C = -(C - A) by abel, inner_neg_left, h.2.1]
    ring
  have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - C) (O - C)
  rw [hinner] at hcos
  have hne : ‖A - C‖ * ‖O - C‖ ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hAC)) (norm_ne_zero_iff.2 (sub_ne_zero.2 hOC))
  have hcos0 : Real.cos (InnerProductGeometry.angle (A - C) (O - C)) = 0 :=
    (mul_eq_zero.1 hcos).resolve_right hne
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _),
    hcos0, Real.arccos_zero]

/-- 直角三角形 OCA で cos∠AOC = OC/OA = 1/3。 -/
theorem cos_angle_AOC {t : ℝ} {O A B C : Plane} (hT : Triangle t O A B) (hC : IsC O A B C) :
    Real.cos (∠ A O C) = 1 / 3 := by
  have hAC : A ≠ C := fun e ↦ by
    have hd := hC.2.2
    rw [← e, hT.2.2.1] at hd
    norm_num at hd
  have h := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two (angle_ACO hC hAC)
  rw [EuclideanGeometry.angle_comm, dist_comm, hT.2.2.1, hC.2.2] at h
  linarith

/-- ∠AOB が鋭角なので C は半直線 OB 上にあり，∠AOC = ∠AOB。 -/
theorem angle_AOC_eq {t : ℝ} {O A B C : Plane} (hT : Triangle t O A B) (hC : IsC O A B C) :
    ∠ A O C = ∠ A O B := by
  have hcos := cos_angle_AOC hT hC
  have hpos : 0 < Real.cos (∠ A O B) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [EuclideanGeometry.angle_nonneg A O B, pi_pos], hT.2.1⟩
  obtain ⟨s, hs⟩ := exists_smul_of_mem_line hC.1
  simp only [EuclideanGeometry.angle, vsub_eq_sub, hs] at hcos hpos ⊢
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · rw [InnerProductGeometry.angle_smul_right_of_neg _ _ hs0,
      InnerProductGeometry.angle_neg_right, Real.cos_pi_sub] at hcos
    linarith
  · have hd := hC.2.2
    rw [dist_eq_norm', hs, zero_smul, norm_zero] at hd
    exact absurd hd zero_ne_one
  · exact InnerProductGeometry.angle_smul_right_of_pos _ _ hs0

/-- (1) 別解（余弦）：cos∠AOB = cos∠AOC = OC/OA = 1/3 より OA→ · OB→ = 3 · t · 1/3 = t。 -/
theorem part1 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    inner ℝ (A - O) (B - O) = t := by
  obtain ⟨hT, hC, -, -⟩ := h
  have hcos := cos_angle_AOC hT hC
  rw [angle_AOC_eq hT hC, EuclideanGeometry.angle] at hcos
  rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, ← vsub_eq_sub, ← vsub_eq_sub, hcos,
    ← dist_eq_norm_vsub', ← dist_eq_norm_vsub', hT.2.2.1, hT.2.2.2]
  ring

end Alt.Cosine

namespace Alt.Coordinate

/-- OC = 1 で C は半直線 OB 上にあるので，OB→ = t OC→（座標では C(1, 0)，B(t, 0)）。 -/
theorem sub_B_eq {t : ℝ} {O A B C : Plane} (hT : Triangle t O A B) (hC : IsC O A B C) :
    B - O = t • (C - O) := by
  have ht := pos_of_triangle hT
  have hb : ‖B - O‖ = t := by rw [← dist_eq_norm', hT.2.2.2]
  obtain ⟨s, hs⟩ := exists_smul_of_mem_line hC.1
  have h1 := inner_eq_of_perp hs hC.2.1
  rw [hb] at h1
  have hs0 : 0 < s := pos_of_mul_pos_left (h1 ▸ inner_pos_of_triangle hT) (by positivity)
  have h2 : s * t = 1 := by
    have hd := hC.2.2
    rw [dist_eq_norm', hs, norm_smul, Real.norm_eq_abs, hb, abs_of_pos hs0] at hd
    exact hd
  rw [hs, smul_smul, mul_comm, h2, one_smul]

/-- CA→ ⊥ OC→（CA→ は y 軸の向き）。 -/
theorem inner_CA_OC {t : ℝ} {O A B C : Plane} (hT : Triangle t O A B) (hC : IsC O A B C) :
    inner ℝ (A - C) (C - O) = 0 := by
  have ht := pos_of_triangle hT
  have h := hC.2.1
  rw [sub_B_eq hT hC, real_inner_smul_right, show C - A = -(A - C) by abel, inner_neg_left] at h
  have : t * inner ℝ (A - C) (C - O) = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left ht.ne'

/-- 三平方の定理より CA² = OA² - OC² = 8（座標では A(1, 2√2)）。 -/
theorem norm_CA_sq {t : ℝ} {O A B C : Plane} (hT : Triangle t O A B) (hC : IsC O A B C) :
    ‖A - C‖ ^ 2 = 8 := by
  have ha : ‖A - O‖ = 3 := by rw [← dist_eq_norm', hT.2.2.1]
  have hc : ‖C - O‖ = 1 := by rw [← dist_eq_norm', hC.2.2]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (inner_CA_OC hT hC)
  rw [show A - C + (C - O) = A - O by abel, ha, hc] at h
  linear_combination -h

/-- OP→ = ((2t + 1)/3) OC→ + (1/3) CA→（座標では P((2t + 1)/3, 2√2/3)）。 -/
theorem sub_P_eq {t : ℝ} {O A B C P : Plane} (hT : Triangle t O A B) (hC : IsC O A B C)
    (hP : IsP A B P) :
    P - O = ((2 * t + 1) / 3 : ℝ) • (C - O) + (1 / 3 : ℝ) • (A - C) := by
  rw [sub_eq_of_isP hP, sub_B_eq hT hC, show A - O = (C - O) + (A - C) by abel]
  module

/-- (2) 別解（座標）：O を原点，OC→，CA→ の向きを座標軸にとると C(1, 0)，A(1, 2√2)，
P((2t + 1)/3, 2√2/3) となり，R(x, 0) とおくと AR→ · OP→ = 0 より x = (2t + 9)/(2t + 1)。 -/
theorem part2 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    dist O R = (2 * t + 9) / (2 * t + 1) := by
  obtain ⟨hT, hC, hP, hRl, hRi⟩ := h
  have ht := pos_of_triangle hT
  have hc : ‖C - O‖ = 1 := by rw [← dist_eq_norm', hC.2.2]
  have h8 := norm_CA_sq hT hC
  have hperp := inner_CA_OC hT hC
  obtain ⟨r, hr⟩ := exists_smul_of_mem_line hRl
  rw [sub_B_eq hT hC, smul_smul] at hr
  generalize r * t = x at hr
  have hRA : R - A = (x - 1) • (C - O) - (A - C) := by
    rw [sub_smul, one_smul, ← hr]; abel
  rw [hRA, sub_P_eq hT hC hP] at hRi
  generalize A - C = v at *
  generalize C - O = u at *
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v u, hperp, hc, h8] at hRi
  have hx : x = (2 * t + 9) / (2 * t + 1) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [dist_eq_norm', hr, norm_smul, hc, mul_one, Real.norm_eq_abs, hx, abs_of_pos (by positivity)]

end Alt.Coordinate

namespace Alt.Similarity

open scoped EuclideanSpace

/-- 平面で c ≠ 0 に垂直なベクトルは，c を 90° 回転したベクトルの実数倍である。 -/
theorem exists_eq_smul_rightAngleRotation (o : Orientation ℝ Plane (Fin 2)) {c a : Plane}
    (hc : c ≠ 0) (h : inner ℝ a c = 0) :
    ∃ k : ℝ, a = k • o.rightAngleRotation c := by
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  refine ⟨o.areaForm c a / ‖c‖ ^ 2, ext_inner_right ℝ fun z ↦ ?_⟩
  have key := o.inner_mul_inner_add_areaForm_mul_areaForm c a z
  rw [real_inner_comm, h, zero_mul, zero_add] at key
  rw [real_inner_smul_left, o.inner_rightAngleRotation_left]
  field_simp
  linarith

/-- 2辺がそれぞれ垂直な2つの鋭角は等しい：平面で a ⊥ c，b ⊥ d，a · b > 0，c · d > 0 ならば，
a，b のなす角と c，d のなす角は等しい。 -/
theorem angle_eq_of_perp {a b c d : Plane} (hac : inner ℝ a c = 0) (hbd : inner ℝ b d = 0)
    (hab : 0 < inner ℝ a b) (hcd : 0 < inner ℝ c d) :
    InnerProductGeometry.angle a b = InnerProductGeometry.angle c d := by
  let o : Orientation ℝ Plane (Fin 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  have hc : c ≠ 0 := by rintro rfl; simp at hcd
  have hd : d ≠ 0 := by rintro rfl; simp at hcd
  obtain ⟨k, rfl⟩ := exists_eq_smul_rightAngleRotation o hc hac
  obtain ⟨l, rfl⟩ := exists_eq_smul_rightAngleRotation o hd hbd
  rw [real_inner_smul_left, real_inner_smul_right, o.inner_comp_rightAngleRotation] at hab
  have hJ := o.rightAngleRotation.toLinearIsometry.angle_map c d
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hJ
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hl : l < 0 := by
      by_contra hl
      push Not at hl
      nlinarith [mul_nonneg (neg_nonneg.2 hk.le) (mul_nonneg hl hcd.le)]
    rw [InnerProductGeometry.angle_smul_left_of_neg _ _ hk,
      InnerProductGeometry.angle_smul_right_of_neg _ _ hl, InnerProductGeometry.angle_neg_neg, hJ]
  · simp at hab
  · have hl : 0 < l := by
      by_contra hl
      push Not at hl
      nlinarith [mul_nonneg hk.le (mul_nonneg (neg_nonneg.2 hl) hcd.le)]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hk,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hl, hJ]

/-- 直角三角形 OCA で，三平方の定理より CA = √(OA² - OC²) = 2√2。 -/
theorem dist_CA {t : ℝ} {O A B C : Plane} (hT : Triangle t O A B) (hC : IsC O A B C) :
    dist C A = 2 * √2 := by
  have h := Alt.Coordinate.norm_CA_sq hT hC
  have h2 : (2 * √2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [dist_eq_norm']
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h.trans h2.symm)

/-- H を線分 CB を 2 : 1 に内分する点とすると，PH→ = (1/3)CA→（PH ∥ CA，PH = CA/3）。 -/
theorem sub_PH {A B C P H : Plane} (hP : IsP A B P) (hH : H = AffineMap.lineMap C B (2 / 3 : ℝ)) :
    P - H = (1 / 3 : ℝ) • (A - C) := by
  rw [hP, hH, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
  module

/-- H を線分 CB を 2 : 1 に内分する点とすると，OH→ = ((2t + 1)/3)OC→（H は半直線 OB 上）。 -/
theorem sub_OH {t : ℝ} {O A B C H : Plane} (hT : Triangle t O A B) (hC : IsC O A B C)
    (hH : H = AffineMap.lineMap C B (2 / 3 : ℝ)) :
    H - O = ((2 * t + 1) / 3 : ℝ) • (C - O) := by
  have hB := Alt.Coordinate.sub_B_eq hT hC
  rw [hH, AffineMap.lineMap_apply_module,
    show (1 - 2 / 3 : ℝ) • C + (2 / 3 : ℝ) • B - O = (1 / 3 : ℝ) • (C - O) + (2 / 3 : ℝ) • (B - O)
      by module, hB]
  module

/-- PH ∥ CA ⊥ OB なので ∠PHO = 90°，つまり H は P から直線 OB に下ろした垂線の足。 -/
theorem angle_PHO {t : ℝ} {O A B C P H : Plane} (hT : Triangle t O A B) (hC : IsC O A B C)
    (hP : IsP A B P) (hH : H = AffineMap.lineMap C B (2 / 3 : ℝ)) : ∠ P H O = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    vsub_eq_sub, vsub_eq_sub, sub_PH hP hH, show O - H = -(H - O) by abel, sub_OH hT hC hH,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, Alt.Coordinate.inner_CA_OC hT hC]
  ring

/-- OH = (2t + 1)/3。 -/
theorem dist_OH {t : ℝ} {O A B C H : Plane} (hT : Triangle t O A B) (hC : IsC O A B C)
    (hH : H = AffineMap.lineMap C B (2 / 3 : ℝ)) : dist O H = (2 * t + 1) / 3 := by
  have ht := pos_of_triangle hT
  have hc : ‖C - O‖ = 1 := by rw [← dist_eq_norm', hC.2.2]
  rw [dist_eq_norm', sub_OH hT hC hH, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hc,
    mul_one]

/-- PH = CA/3 = 2√2/3。 -/
theorem dist_PH {t : ℝ} {O A B C P H : Plane} (hT : Triangle t O A B) (hC : IsC O A B C)
    (hP : IsP A B P) (hH : H = AffineMap.lineMap C B (2 / 3 : ℝ)) : dist P H = 2 * √2 / 3 := by
  rw [dist_eq_norm, sub_PH hP hH, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
    ← dist_eq_norm', dist_CA hT hC]
  ring

/-- H は半直線 OB 上にあるので ∠POB = ∠POH。 -/
theorem angle_POB_eq {t : ℝ} {O A B C P H : Plane} (hT : Triangle t O A B) (hC : IsC O A B C)
    (hH : H = AffineMap.lineMap C B (2 / 3 : ℝ)) : ∠ P O B = ∠ P O H := by
  have ht := pos_of_triangle hT
  simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_OH hT hC hH, Alt.Coordinate.sub_B_eq hT hC,
    InnerProductGeometry.angle_smul_right_of_pos _ _ ht,
    InnerProductGeometry.angle_smul_right_of_pos _ _ (show 0 < (2 * t + 1) / 3 by positivity)]

/-- 直角三角形 PHO で tan∠POB = tan∠POH = PH/OH = 2√2/(2t + 1)。 -/
theorem tan_angle_POB {t : ℝ} {O A B C P : Plane} (hT : Triangle t O A B) (hC : IsC O A B C)
    (hP : IsP A B P) : Real.tan (∠ P O B) = 2 * √2 / (2 * t + 1) := by
  have ht := pos_of_triangle hT
  obtain ⟨H, hH⟩ : ∃ H, H = AffineMap.lineMap C B (2 / 3 : ℝ) := ⟨_, rfl⟩
  have hOH := dist_OH hT hC hH
  have hOH0 : dist O H ≠ 0 := by rw [hOH]; positivity
  have key := EuclideanGeometry.tan_angle_mul_dist_of_angle_eq_pi_div_two (angle_PHO hT hC hP hH)
    (Or.inr (dist_ne_zero.1 hOH0))
  rw [angle_POB_eq hT hC hH, EuclideanGeometry.angle_comm, eq_div_of_mul_eq hOH0 key,
    dist_PH hT hC hP hH, hOH]
  field_simp

/-- AR ⊥ OP より CR→ · OP→ = CA→ · OP→ = CA²/3 > 0 で，OC→ · OP→ > 0 なので，
R は C から見て B の側にある（CR→ = s OC→，s > 0）。 -/
theorem exists_pos_sub_RC {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    ∃ s : ℝ, 0 < s ∧ R - C = s • (C - O) := by
  obtain ⟨hT, hC, hP, hRl, hRi⟩ := h
  have ht := pos_of_triangle hT
  have hc : ‖C - O‖ = 1 := by rw [← dist_eq_norm', hC.2.2]
  have h8 := Alt.Coordinate.norm_CA_sq hT hC
  have hperp := Alt.Coordinate.inner_CA_OC hT hC
  obtain ⟨r, hr⟩ := exists_smul_of_mem_line hRl
  rw [Alt.Coordinate.sub_B_eq hT hC, smul_smul] at hr
  refine ⟨r * t - 1, ?_, by rw [sub_smul, one_smul, ← hr]; abel⟩
  have hRA : R - A = (r * t - 1) • (C - O) - (A - C) := by
    rw [sub_smul, one_smul, ← hr]; abel
  rw [hRA, Alt.Coordinate.sub_P_eq hT hC hP] at hRi
  generalize r * t - 1 = s at *
  generalize A - C = v at *
  generalize C - O = u at *
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v u, hperp, hc, h8] at hRi
  nlinarith

/-- AC ⊥ OB，AR ⊥ OP なので ∠CAR = ∠POB（直角三角形 ACR と PHO は相似）。 -/
theorem angle_CAR {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    ∠ C A R = ∠ P O B := by
  have hab := part1 h
  obtain ⟨s, -, hs⟩ := exists_pos_sub_RC h
  obtain ⟨hT, hC, hP, -, hRi⟩ := h
  have ht := pos_of_triangle hT
  have hb : ‖B - O‖ = t := by rw [← dist_eq_norm', hT.2.2.2]
  have h8 := Alt.Coordinate.norm_CA_sq hT hC
  have hperp := Alt.Coordinate.inner_CA_OC hT hC
  rw [EuclideanGeometry.angle_comm P O B]
  refine angle_eq_of_perp hC.2.1 hRi ?_ ?_
  · rw [vsub_eq_sub, vsub_eq_sub, show R - A = s • (C - O) - (A - C) by rw [← hs]; abel,
      show C - A = -(A - C) by abel, inner_neg_left, inner_sub_right, real_inner_smul_right,
      hperp, real_inner_self_eq_norm_sq, h8]
    norm_num
  · rw [vsub_eq_sub, vsub_eq_sub, sub_eq_of_isP hP, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm, hab, real_inner_self_eq_norm_sq, hb]
    positivity

/-- 直角三角形 ACR で CR = CA · tan∠CAR = 2√2 · 2√2/(2t + 1) = 8/(2t + 1)。 -/
theorem dist_CR {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    dist C R = 8 / (2 * t + 1) := by
  obtain ⟨s, -, hs⟩ := exists_pos_sub_RC h
  have hCA := dist_CA h.1 h.2.1
  have hAC : A ≠ C := fun e ↦ by
    rw [e, dist_self] at hCA
    have : 0 < √2 := by positivity
    linarith
  have hRCA : ∠ R C A = π / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      vsub_eq_sub, vsub_eq_sub, hs, real_inner_smul_left, real_inner_comm,
      Alt.Coordinate.inner_CA_OC h.1 h.2.1, mul_zero]
  have key := EuclideanGeometry.tan_angle_mul_dist_of_angle_eq_pi_div_two hRCA (Or.inr hAC)
  have ht := pos_of_triangle h.1
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [angle_CAR h, tan_angle_POB h.1 h.2.1 h.2.2.1, dist_comm A C, hCA] at key
  rw [dist_comm, ← key]
  field_simp
  linear_combination 4 * h2

/-- R は C から見て B の側にあるので OR = OC + CR = 1 + CR。 -/
theorem dist_OR {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    dist O R = 1 + dist C R := by
  obtain ⟨s, hs0, hs⟩ := exists_pos_sub_RC h
  have hc : ‖C - O‖ = 1 := by rw [← dist_eq_norm', h.2.1.2.2]
  rw [dist_eq_norm', dist_eq_norm',
    show R - O = (1 + s) • (C - O) by rw [add_smul, one_smul, ← hs]; abel, hs, norm_smul,
    norm_smul, hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0, abs_of_pos (by positivity)]
  ring

/-- (2) 別解（直角三角形の相似）：P から直線 OB に下ろした垂線の足を H とすると，
AC ⊥ OB，AR ⊥ OP より直角三角形 ACR と PHO は相似で，CR = CA · PH/OH = 8/(2t + 1)。
R は C から見て B の側にあるので OR = 1 + 8/(2t + 1) = (2t + 9)/(2t + 1)。 -/
theorem part2 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    dist O R = (2 * t + 9) / (2 * t + 1) := by
  have ht := pos_of_triangle h.1
  rw [dist_OR h, dist_CR h]
  field_simp
  ring

end Alt.Similarity

end NyushiMath.Osaka.Y2025.Common.PerpendicularFoot
