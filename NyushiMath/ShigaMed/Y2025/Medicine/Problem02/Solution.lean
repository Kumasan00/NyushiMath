module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.ParametricCurve
import NyushiMath.Lib.RegionBetween

/-!
# 滋賀医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2025/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2025.Medicine.Problem02

open MeasureTheory EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O。 -/
def O : Plane := !₂[0, 0]

/-- 点 A(1, 0)。 -/
def A : Plane := !₂[1, 0]

/-- 点 B の条件：第1象限にあり，x 座標が 1，OB = 2。 -/
def IsB (B : Plane) : Prop := (0 < B 0 ∧ 0 < B 1) ∧ B 0 = 1 ∧ dist O B = 2

/-- 点 Q の条件：直線 OP 上にあり，x 座標が 1 以下，PQ = 2。 -/
def IsQ (P Q : Plane) : Prop := Q ∈ line[ℝ, O, P] ∧ Q 0 ≤ 1 ∧ dist P Q = 2

/-- 問題の設定：点 B と，線分 AB 上の点 P があり，∠AOP = θ
（`∠` の値は 0 以上 π 以下なので，0 ≦ θ ≦ π はこの条件に含まれる）。 -/
def Setting (θ : ℝ) (B P : Plane) : Prop := IsB B ∧ P ∈ segment ℝ A B ∧ ∠ A O P = θ

/-- Q の軌跡 L：P が線分 AB 上を動くときの点 Q 全体。 -/
def L (B : Plane) : Set Plane := {Q | ∃ P ∈ segment ℝ A B, IsQ P Q}

/-- (3) の対象：L 上で y 座標が最小となる点全体。 -/
def lowest (B : Plane) : Set Plane := {Q ∈ L B | ∀ R ∈ L B, Q 1 ≤ R 1}

/-- x 軸。 -/
def xAxis : Set Plane := {p | p 1 = 0}

/-- L と x 軸で囲まれた部分：L 上にも x 軸上にもない点のうち，L と x 軸の和集合の補集合で属する
連結成分が有界なもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (B : Plane) : Set Plane :=
  closure {p | p ∉ L B ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (L B ∪ xAxis)ᶜ p)}

/-- OB = 2 より B の y 座標 t は 1 + t² = 2² を満たし，t > 0 なので B(1, √3)。 -/
theorem isB_iff (B : Plane) : IsB B ↔ B = !₂[1, √3] := by
  rw [NyushiMath.eq_vec_iff_fin_two]
  have hd : dist O B ^ 2 = B 0 ^ 2 + B 1 ^ 2 := by
    rw [NyushiMath.dist_sq_eq_fin_two]
    simp [O]
  constructor
  · rintro ⟨⟨-, h₁⟩, h₀, h⟩
    rw [h, h₀] at hd
    exact ⟨h₀, ((sqrt_eq_iff_mul_self_eq_of_pos h₁).2 (by linarith)).symm⟩
  · rintro ⟨h₀, h₁⟩
    rw [h₀, h₁, sq_sqrt (by norm_num)] at hd
    refine ⟨⟨by rw [h₀]; norm_num, by rw [h₁]; positivity⟩, h₀, ?_⟩
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).1 (by linarith)

/-- 線分 AB は x = 1，0 ≤ y ≤ √3 の部分。 -/
theorem mem_segment_iff {B : Plane} (hB : IsB B) (P : Plane) :
    P ∈ segment ℝ A B ↔ P 0 = 1 ∧ P 1 ∈ Set.Icc 0 √3 := by
  have h3 : 0 < √3 := by positivity
  rw [(isB_iff B).1 hB, segment_eq_image', Set.mem_image]
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    simp only [A, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    refine ⟨by simp, ?_, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨P 1 / √3, ⟨by positivity, (div_le_one h3).2 h₂⟩, ?_⟩
    ext i
    fin_cases i
    · simp [A, h₀]
    · simp [A, h3.ne']

/-- 点 B の条件を満たす点が存在する。 -/
theorem exists_isB : ∃ B, IsB B := ⟨_, (isB_iff _).2 rfl⟩

/-- P が線分 AB 上のどこにあっても，点 Q の条件を満たす点が存在する。 -/
theorem exists_isQ {B P : Plane} (hB : IsB B) (hP : P ∈ segment ℝ A B) : ∃ Q, IsQ P Q := by
  -- Q は P から O の向きに 2 だけ進んだ点
  have h₀ := ((mem_segment_iff hB P).1 hP).1
  have hd : 0 < dist O P := dist_pos.2 fun h ↦ by simp [← h, O] at h₀
  refine ⟨AffineMap.lineMap O P (1 - 2 / dist O P), AffineMap.lineMap_mem_affineSpan_pair _ _ _,
    ?_, ?_⟩
  · have : 0 < 2 / dist O P := by positivity
    have hO : O 0 = 0 := rfl
    simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      h₀, hO, smul_eq_mul]
    linarith
  · rw [dist_right_lineMap, sub_sub_cancel, norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hd.ne']

/-- P(1, t) に対して cos∠AOP = OA/OP = 1/OP。 -/
theorem cos_angle {P : Plane} (h₀ : P 0 = 1) : cos (∠ A O P) = 1 / dist O P := by
  have hO : O = 0 := by ext i; fin_cases i <;> simp [O]
  have hA : ‖A‖ = 1 := by simp [NyushiMath.norm_eq_fin_two, A]
  rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub, vsub_eq_sub, hO,
    sub_zero, sub_zero, dist_zero_left, hA, one_mul, NyushiMath.inner_eq_fin_two, h₀]
  simp [A]

/-- (1) OP = 1/cos θ。 -/
theorem part1 (θ : ℝ) (B P : Plane) (h : Setting θ B P) : dist O P = 1 / cos θ := by
  obtain ⟨hB, hP, rfl⟩ := h
  rw [cos_angle ((mem_segment_iff hB P).1 hP).1, one_div_one_div]

/-- 0 ≤ θ ≤ π/3 のとき cos θ > 0。 -/
theorem cos_pos_of_mem {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 3)) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩

/-- P が線分 AB 上にあり，∠AOP = θ となるのは，0 ≤ θ ≤ π/3 で P(1, tan θ) のとき。 -/
theorem setting_iff {θ : ℝ} {B P : Plane} (hB : IsB B) :
    Setting θ B P ↔ θ ∈ Set.Icc 0 (π / 3) ∧ P = !₂[1, tan θ] := by
  have hπ := pi_pos
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  constructor
  · intro h
    have h₁ := part1 θ B P h
    obtain ⟨-, hP, hθ⟩ := h
    obtain ⟨h₀, ht₀, ht₁⟩ := (mem_segment_iff hB P).1 hP
    have hd : dist O P ^ 2 = 1 + P 1 ^ 2 := by
      rw [NyushiMath.dist_sq_eq_fin_two, h₀]
      simp [O]
    have hθ₀ : 0 ≤ θ := hθ ▸ EuclideanGeometry.angle_nonneg _ _ _
    have hθ₁ : θ ≤ π := hθ ▸ EuclideanGeometry.angle_le_pi _ _ _
    -- 1 ≤ OP ≤ 2 より 1/2 ≤ cos θ
    have hd₁ : 0 < dist O P := by
      refine lt_of_le_of_ne dist_nonneg fun h ↦ ?_
      rw [← h] at hd
      nlinarith
    have hd₂ : dist O P ≤ 2 := by nlinarith
    have hc : 1 / 2 ≤ cos θ := by
      rw [← hθ, cos_angle h₀]
      exact one_div_le_one_div_of_le hd₁ hd₂
    have hθ₂ : θ ≤ π / 3 := by
      rw [← cos_pi_div_three] at hc
      exact (strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨hθ₀, hθ₁⟩).1 hc
    refine ⟨⟨hθ₀, hθ₂⟩, NyushiMath.eq_vec_iff_fin_two.2 ⟨h₀, ?_⟩⟩
    -- P の y 座標 t は t² = OP² - 1 = 1/cos²θ - 1 = tan²θ，t ≥ 0
    have hc₀ : cos θ ≠ 0 := by linarith
    refine (sq_eq_sq₀ ht₀ (tan_nonneg_of_nonneg_of_le_pi_div_two hθ₀ (by linarith))).1 ?_
    rw [h₁, one_div, inv_pow, ← inv_one_add_tan_sq hc₀, inv_inv] at hd
    linarith
  · rintro ⟨hθ, rfl⟩
    have hc := cos_pos_of_mem hθ
    refine ⟨hB, (mem_segment_iff hB _).2 ⟨rfl, ?_, ?_⟩, ?_⟩
    · exact tan_nonneg_of_nonneg_of_le_pi_div_two hθ.1 (by linarith [hθ.2])
    · rw [← tan_pi_div_three]
      exact strictMonoOn_tan.monotoneOn ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        ⟨by linarith, by linarith⟩ hθ.2
    · -- cos∠AOP = 1/OP = cos θ
      refine injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
        ⟨hθ.1, by linarith [hθ.2]⟩ ?_
      rw [cos_angle rfl, one_div, inv_eq_iff_eq_inv]
      refine (sq_eq_sq₀ dist_nonneg (inv_pos.2 hc).le).1 ?_
      rw [NyushiMath.dist_sq_eq_fin_two, inv_pow, ← inv_one_add_tan_sq hc.ne', inv_inv]
      simp [O]

/-- P(1, tan θ) のとき，点 Q の条件を満たすのは (1 - 2cos θ, tan θ - 2sin θ) だけ
（Q は P から O の向きに 2 だけ進んだ点）。 -/
theorem isQ_iff {θ : ℝ} (hc : 0 < cos θ) (Q : Plane) :
    IsQ !₂[1, tan θ] Q ↔ Q = !₂[1 - 2 * cos θ, tan θ - 2 * sin θ] := by
  have ht : tan θ * cos θ = sin θ := tan_mul_cos hc.ne'
  have h1 := sin_sq_add_cos_sq θ
  constructor
  · rintro ⟨hQ, hQ₀, hd⟩
    obtain ⟨s, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).1 hQ
    have hs : (AffineMap.lineMap O !₂[1, tan θ] s : Plane) = !₂[s, s * tan θ] := by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module', O]
    rw [hs] at hQ₀ hd ⊢
    simp only [Matrix.cons_val_zero] at hQ₀
    -- PQ² = (1 - s)²(1 + tan²θ) = 4 より (1 - s)² = (2cos θ)²
    have hd2 := NyushiMath.dist_sq_eq_fin_two (!₂[1, tan θ] : Plane) !₂[s, s * tan θ]
    rw [hd] at hd2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd2
    have h2 : (1 - s) ^ 2 = (2 * cos θ) ^ 2 := by
      linear_combination (-(cos θ ^ 2)) * hd2 +
        (-(1 - s) ^ 2 * (tan θ * cos θ + sin θ)) * ht - (1 - s) ^ 2 * h1
    have h3 : 1 - s = 2 * cos θ := (sq_eq_sq₀ (by linarith) (by linarith)).1 h2
    rw [show s = 1 - 2 * cos θ by linarith, NyushiMath.vec_eq_iff_fin_two]
    exact ⟨rfl, by linear_combination (-2) * ht⟩
  · rintro rfl
    refine ⟨?_, by simpa using hc.le, ?_⟩
    · refine (mem_affineSpan_pair_iff_exists_lineMap_eq).2 ⟨1 - 2 * cos θ, ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply_module', O]
      · simp only [AffineMap.lineMap_apply_module', O, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, Fin.mk_one, Matrix.cons_val_one, smul_eq_mul]
        simp only [Matrix.cons_val_fin_one]
        linear_combination (-2) * ht
    · refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
      rw [NyushiMath.dist_sq_eq_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination 4 * h1

/-- (2) Q の座標は (1 - 2cos θ, tan θ - 2sin θ)。 -/
theorem part2 (θ : ℝ) (B P Q : Plane) (h : Setting θ B P) (hQ : IsQ P Q) :
    Q = !₂[1 - 2 * cos θ, tan θ - 2 * sin θ] := by
  obtain ⟨hθ, rfl⟩ := (setting_iff h.1).1 h
  exact (isQ_iff (cos_pos_of_mem hθ) Q).1 hQ

/-- 軌跡 L は x = 1 - 2cos θ，y = tan θ - 2sin θ（0 ≤ θ ≤ π/3）で表される曲線。 -/
theorem L_eq {B : Plane} (hB : IsB B) :
    L B = (fun θ ↦ !₂[1 - 2 * cos θ, tan θ - 2 * sin θ]) '' Set.Icc 0 (π / 3) := by
  ext Q
  constructor
  · rintro ⟨P, hP, hQ⟩
    exact ⟨∠ A O P, ((setting_iff hB).1 ⟨hB, hP, rfl⟩).1, (part2 _ B P Q ⟨hB, hP, rfl⟩ hQ).symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨_, ((setting_iff hB).2 ⟨hθ, rfl⟩).2.1, (isQ_iff (cos_pos_of_mem hθ) _).2 rfl⟩

/-- y'(θ) = 1/cos²θ - 2cos θ = (1 - 2cos³θ)/cos²θ。 -/
theorem hasDerivAt_y {θ : ℝ} (hc : 0 < cos θ) :
    HasDerivAt (fun θ ↦ tan θ - 2 * sin θ) ((1 - 2 * cos θ ^ 3) / cos θ ^ 2) θ := by
  convert (hasDerivAt_tan hc.ne').sub ((hasDerivAt_sin θ).const_mul 2) using 1
  field_simp

/-- y(θ) は 0 ≤ θ ≤ π/3 で連続。 -/
theorem continuousOn_y : ContinuousOn (fun θ ↦ tan θ - 2 * sin θ) (Set.Icc 0 (π / 3)) :=
  fun _ hθ ↦ (hasDerivAt_y (cos_pos_of_mem hθ)).continuousAt.continuousWithinAt

/-- y'(α) = 0，すなわち cos³α = 1/2 となる α が 0 ≤ α ≤ π/3 にある
（cos³θ は 1 から 1/8 まで変わるから）。 -/
theorem exists_alpha : ∃ α ∈ Set.Icc 0 (π / 3), cos α ^ 3 = 1 / 2 := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc (cos (π / 3) ^ 3) (cos 0 ^ 3) := by
    rw [cos_pi_div_three, cos_zero]
    norm_num
  exact intermediate_value_Icc' (f := fun θ ↦ cos θ ^ 3) (by positivity)
    (by fun_prop) h

/-- 増減表：cos³α = 1/2 のとき，y(θ) は θ = α でだけ最小になる
（0 ≤ θ ≤ α で減少，α ≤ θ ≤ π/3 で増加）。 -/
theorem y_alpha_lt {α θ : ℝ} (hα : α ∈ Set.Icc 0 (π / 3)) (h3 : cos α ^ 3 = 1 / 2)
    (hθ : θ ∈ Set.Icc 0 (π / 3)) (hne : θ ≠ α) :
    tan α - 2 * sin α < tan θ - 2 * sin θ := by
  have hπ := pi_pos
  refine NyushiMath.lt_of_strictAntiOn_Icc_of_strictMonoOn_Icc (a := 0) (c := π / 3)
    (f := fun θ ↦ tan θ - 2 * sin θ) ?_ ?_ hα hθ hne
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (continuousOn_y.mono (Set.Icc_subset_Icc_right hα.2)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx' : x ∈ Set.Icc 0 (π / 3) := ⟨hx.1.le, hx.2.le.trans hα.2⟩
    have hc := cos_pos_of_mem hx'
    have hlt : cos α < cos x := strictAntiOn_cos ⟨hx.1.le, by linarith [hx'.2]⟩
      ⟨hα.1, by linarith [hα.2]⟩ hx.2
    have : cos α ^ 3 < cos x ^ 3 := pow_lt_pow_left₀ hlt (cos_pos_of_mem hα).le (by norm_num)
    rw [(hasDerivAt_y hc).deriv]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_y.mono (Set.Icc_subset_Icc_left hα.1)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx' : x ∈ Set.Icc 0 (π / 3) := ⟨hα.1.trans hx.1.le, hx.2.le⟩
    have hc := cos_pos_of_mem hx'
    have hlt : cos x < cos α := strictAntiOn_cos ⟨hα.1, by linarith [hα.2]⟩
      ⟨hx'.1, by linarith [hx'.2]⟩ hx.1
    have : cos x ^ 3 < cos α ^ 3 := pow_lt_pow_left₀ hlt hc.le (by norm_num)
    rw [(hasDerivAt_y hc).deriv]
    exact div_pos (by linarith) (by positivity)

/-- cos³α = 1/2 のとき 2cos α = 2^{2/3}（どちらも3乗すると 4）。 -/
theorem two_mul_cos_alpha {α : ℝ} (hα : α ∈ Set.Icc 0 (π / 3)) (h3 : cos α ^ 3 = 1 / 2) :
    2 * cos α = 2 ^ (2 / 3 : ℝ) := by
  have hc := cos_pos_of_mem hα
  refine (pow_left_inj₀ (by linarith) (by positivity) three_ne_zero).1 ?_
  rw [mul_pow, h3, ← rpow_mul_natCast zero_le_two]
  norm_num

/-- cos³α = 1/2 のとき tan α - 2sin α = -(2^{2/3} - 1)^{3/2}
（1/cos²α = 2cos α = 2^{2/3} より tan²α = 1/cos²α - 1 = 2^{2/3} - 1）。 -/
theorem y_alpha {α : ℝ} (hα : α ∈ Set.Icc 0 (π / 3)) (h3 : cos α ^ 3 = 1 / 2) :
    tan α - 2 * sin α = -((2 : ℝ) ^ (2 / 3 : ℝ) - 1) ^ (3 / 2 : ℝ) := by
  have hc := cos_pos_of_mem hα
  have ht : tan α * cos α = sin α := tan_mul_cos hc.ne'
  have ht₀ : 0 ≤ tan α :=
    tan_nonneg_of_nonneg_of_le_pi_div_two hα.1 (by linarith [hα.2, pi_pos])
  -- 2cos α - 1 = tan²α
  have h : 2 * cos α - 1 = tan α ^ 2 := by
    have h1 := sin_sq_add_cos_sq α
    have : cos α ^ 2 * (2 * cos α - 1 - tan α ^ 2) = 0 := by
      linear_combination 2 * h3 - h1 - (tan α * cos α + sin α) * ht
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  rw [← two_mul_cos_alpha hα h3, h, ← rpow_natCast, ← rpow_mul ht₀]
  norm_num
  linear_combination 2 * ht - tan α * h

/-- cos³α = 1/2 の α でだけ y(θ) が最小になるなら，L 上で y 座標が最小となる点は θ = α の点
(1 - 2^{2/3}, -(2^{2/3} - 1)^{3/2}) だけ。 -/
theorem lowest_eq {B : Plane} (hB : IsB B) {α : ℝ} (hα : α ∈ Set.Icc 0 (π / 3))
    (h3 : cos α ^ 3 = 1 / 2)
    (hmin : ∀ θ ∈ Set.Icc 0 (π / 3), θ ≠ α → tan α - 2 * sin α < tan θ - 2 * sin θ) :
    lowest B =
      {!₂[1 - 2 ^ (2 / 3 : ℝ), -((2 : ℝ) ^ (2 / 3 : ℝ) - 1) ^ (3 / 2 : ℝ)]} := by
  rw [← y_alpha hα h3, ← two_mul_cos_alpha hα h3]
  ext Q
  simp only [lowest, L_eq hB, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨θ, hθ, rfl⟩, h⟩
    by_contra hne
    have h₁ := h _ ⟨α, hα, rfl⟩
    have h₂ := hmin θ hθ fun h ↦ hne (by rw [h])
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₁
    linarith
  · rintro rfl
    refine ⟨⟨α, hα, rfl⟩, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rcases eq_or_ne θ α with rfl | hne
    · exact le_rfl
    · exact (hmin θ hθ hne).le

/-- (3) L 上で y 座標が最小となる点はただ1つで，その座標は
(1 - 2^{2/3}, -(2^{2/3} - 1)^{3/2})。 -/
theorem part3 (B : Plane) (hB : IsB B) :
    lowest B =
      {!₂[1 - 2 ^ (2 / 3 : ℝ), -((2 : ℝ) ^ (2 / 3 : ℝ) - 1) ^ (3 / 2 : ℝ)]} := by
  obtain ⟨α, hα, h3⟩ := exists_alpha
  exact lowest_eq hB hα h3 fun θ hθ hne ↦ y_alpha_lt hα h3 hθ hne

/-- x(θ) = 1 - 2cos θ は 0 ≤ θ ≤ π/3 で単調に増加する。 -/
theorem strictMonoOn_x : StrictMonoOn (fun θ ↦ 1 - 2 * cos θ) (Set.Icc 0 (π / 3)) :=
  fun a ha b hb hab ↦ by
    have hπ := pi_pos
    have := strictAntiOn_cos ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩ hab
    dsimp only
    linarith

/-- 0 ≤ θ ≤ π/3 で x(θ) は -1 から 0 までのすべての値をとる。 -/
theorem image_x : (fun θ ↦ 1 - 2 * cos θ) '' Set.Icc 0 (π / 3) = Set.Icc (-1) 0 := by
  have h := ContinuousOn.image_Icc (f := fun θ ↦ 1 - 2 * cos θ) (a := 0) (b := π / 3)
    (by positivity) (by fun_prop)
  have hs := strictMonoOn_x.monotoneOn
  have hπ : (0 : ℝ) ≤ π / 3 := by positivity
  apply Set.Subset.antisymm
  · rintro _ ⟨θ, hθ, rfl⟩
    have h₁ := hs ⟨le_rfl, hπ⟩ hθ hθ.1
    have h₂ := hs hθ ⟨hπ, le_rfl⟩ hθ.2
    simp only [cos_zero, cos_pi_div_three] at h₁ h₂
    constructor <;> linarith
  · have := intermediate_value_Icc (f := fun θ ↦ 1 - 2 * cos θ) hπ (by fun_prop)
    simp only [cos_zero, cos_pi_div_three] at this
    norm_num at this
    exact this

/-- 0 < θ < π/3 で y(θ) = sin θ(1 - 2cos θ)/cos θ < 0。 -/
theorem y_neg {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 3)) : tan θ - 2 * sin θ < 0 := by
  have hπ := pi_pos
  have hc := cos_pos_of_mem ⟨hθ.1.le, hθ.2.le⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have h2 : 1 / 2 < cos θ := by
    rw [← cos_pi_div_three]
    exact strictAntiOn_cos ⟨hθ.1.le, by linarith [hθ.2]⟩ ⟨by linarith, by linarith⟩ hθ.2
  have : tan θ - 2 * sin θ = sin θ * (1 - 2 * cos θ) / cos θ := by
    rw [tan_eq_sin_div_cos]
    field_simp
  rw [this]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (by linarith)) hc

/-- L は連続関数 Y のグラフ y = Y(x)（-1 ≤ x ≤ 0）として表される（x(θ) が単調に増加するから）。 -/
theorem exists_graph :
    ∃ Y : ℝ → ℝ, Continuous Y ∧
      ∀ θ ∈ Set.Icc 0 (π / 3), Y (1 - 2 * cos θ) = tan θ - 2 * sin θ :=
  NyushiMath.exists_continuous_comp_eq_of_strictMonoOn (by positivity) continuousOn_y
    (by fun_prop) strictMonoOn_x

/-- L と x 軸で囲まれた部分は，-1 ≤ x ≤ 0，Y(x) ≤ y ≤ 0 の表す図形（平面の点 (x, y) を `ℝ × ℝ` の
元とみなす）。 -/
theorem preimage_region {B : Plane} (hB : IsB B) {Y : ℝ → ℝ} (hY : Continuous Y)
    (h : ∀ θ ∈ Set.Icc 0 (π / 3), Y (1 - 2 * cos θ) = tan θ - 2 * sin θ) :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region B =
      {p | p.1 ∈ Set.Icc (-1) 0 ∧ p.2 ∈ Set.Icc (Y p.1) 0} := by
  -- L の点は -1 ≤ x ≤ 0，y = Y(x) を満たす点
  have hL (q : ℝ × ℝ) : (!₂[q.1, q.2] : Plane) ∈ L B ↔ q.1 ∈ Set.Icc (-1) 0 ∧ q.2 = Y q.1 := by
    rw [L_eq hB, ← image_x]
    constructor
    · rintro ⟨θ, hθ, hq⟩
      obtain ⟨h₁, h₂⟩ := NyushiMath.vec_eq_iff_fin_two.1 hq
      exact ⟨⟨θ, hθ, h₁⟩, by rw [← h₁, ← h₂, h θ hθ]⟩
    · rintro ⟨⟨θ, hθ, h₁⟩, h₂⟩
      dsimp only at h₁
      exact ⟨θ, hθ, NyushiMath.vec_eq_iff_fin_two.2 ⟨h₁, by rw [h₂, ← h₁, h θ hθ]⟩⟩
  have hπ : (0 : ℝ) ≤ π / 3 := by positivity
  have hY₀ : Y (-1) = 0 := by
    have := h 0 ⟨le_rfl, hπ⟩
    norm_num at this
    exact this
  have hY₁ : Y 0 = 0 := by
    have := h (π / 3) ⟨hπ, le_rfl⟩
    rw [cos_pi_div_three, tan_pi_div_three, sin_pi_div_three] at this
    norm_num at this
    linarith
  rw [region, NyushiMath.preimage_toLp_fin_two_closure_enclosed]
  refine NyushiMath.closure_enclosed_eq_between_of_graphs (v := fun _ ↦ 0) hY.continuousOn
    continuousOn_const (by norm_num) (fun x hx ↦ ?_) hY₀ hY₁ ?_ ?_ ?_ ?_
  · -- -1 < x < 0 で Y(x) < 0
    have hx' : x ∈ (fun θ ↦ 1 - 2 * cos θ) '' Set.Icc 0 (π / 3) := image_x ▸ ⟨hx.1.le, hx.2.le⟩
    obtain ⟨θ, hθ, rfl⟩ := hx'
    dsimp only at hx ⊢
    rw [h θ hθ]
    refine y_neg ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩
    · rintro rfl
      rw [cos_zero] at hx
      linarith [hx.1]
    · rintro rfl
      rw [cos_pi_div_three] at hx
      linarith [hx.2]
  · rintro q (hq | hq)
    · exact Or.inl ((hL q).1 hq).2
    · exact Or.inr hq
  · exact fun x hx ↦ Or.inl ((hL (x, Y x)).2 ⟨hx, rfl⟩)
  · exact fun x _ ↦ Or.inr rfl
  · -- x < -1，0 < x では x 軸しかないので，上か下へ遠くへ行ける
    refine fun p hp hx ↦
      NyushiMath.not_isBounded_connectedComponentIn_of_notMem_Icc (w := fun _ ↦ 0) ?_ hp hx
    rintro q (hq | hq) hq'
    · exact absurd ((hL q).1 hq).1 hq'
    · exact hq

/-- 囲まれた部分の面積は S = ∫_{-1}^0 (-y) dx = ∫_0^{π/3} (-y(θ))・2sin θ dθ（x = 1 - 2cos θ，
dx/dθ = 2sin θ と置換する）。 -/
theorem area_eq_integral {B : Plane} (hB : IsB B) :
    (volume (region B)).toReal =
      ∫ θ in 0..π / 3, -(tan θ - 2 * sin θ) * (2 * sin θ) := by
  obtain ⟨Y, hY, h⟩ := exists_graph
  have hπ : (0 : ℝ) ≤ π / 3 := by positivity
  rw [← NyushiMath.volume_preimage_toLp_fin_two, preimage_region hB hY h,
    NyushiMath.area_between (g := fun _ ↦ 0) (by norm_num) hY.integrableOn_Icc
      continuous_const.integrableOn_Icc fun x hx ↦ ?_]
  · have hx (θ : ℝ) : HasDerivAt (fun θ ↦ 1 - 2 * cos θ) (2 * sin θ) θ := by
      simpa using ((hasDerivAt_cos θ).const_mul 2).const_sub 1
    have hs := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 3)
      (g := fun x ↦ 0 - Y x) (fun θ _ ↦ hx θ) (by fun_prop) (by fun_prop)
    rw [cos_zero, cos_pi_div_three, show (1 : ℝ) - 2 * 1 = -1 by norm_num,
      show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num] at hs
    rw [← hs]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hπ] at hθ
    simp only [Function.comp_apply, h θ hθ, zero_sub]
  · -- -1 ≤ x ≤ 0 で Y(x) ≤ 0
    rw [← image_x] at hx
    obtain ⟨θ, hθ, rfl⟩ := hx
    dsimp only
    rw [h θ hθ]
    rcases eq_or_lt_of_le hθ.1 with rfl | h₀
    · simp
    rcases eq_or_lt_of_le hθ.2 with rfl | h₁
    · rw [tan_pi_div_three, sin_pi_div_three]
      linarith
    · exact (y_neg ⟨h₀, h₁⟩).le

/-- 1/cos θ = cos θ/(1 - sin²θ) = (1/2){cos θ/(1 + sin θ) + cos θ/(1 - sin θ)} の原始関数は
(1/2)log{(1 + sin θ)/(1 - sin θ)}。 -/
theorem hasDerivAt_log_sin {θ : ℝ} (hc : 0 < cos θ) :
    HasDerivAt (fun θ ↦ 1 / 2 * log ((1 + sin θ) / (1 - sin θ))) (1 / cos θ) θ := by
  have h1 := sin_sq_add_cos_sq θ
  have h₁ : 0 < 1 + sin θ := by nlinarith [neg_one_le_sin θ, sin_le_one θ]
  have h₂ : 0 < 1 - sin θ := by nlinarith [neg_one_le_sin θ, sin_le_one θ]
  have hd := (((hasDerivAt_sin θ).const_add 1).div ((hasDerivAt_sin θ).const_sub 1) h₂.ne').log
    (div_pos h₁ h₂).ne'
  convert hd.const_mul (1 / 2) using 1
  simp only [Pi.div_apply]
  field_simp
  linear_combination (-2) * h1

/-- ∫_0^{π/3} dθ/cos θ = (1/2)log{(1 + √3/2)/(1 - √3/2)} = log(2 + √3)。 -/
theorem integral_one_div_cos : ∫ θ in 0..π / 3, 1 / cos θ = log (2 + √3) := by
  have hπ : (0 : ℝ) ≤ π / 3 := by positivity
  have hc : ∀ θ ∈ Set.uIcc 0 (π / 3), 0 < cos θ := fun θ hθ ↦
    cos_pos_of_mem (Set.uIcc_of_le hπ ▸ hθ)
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h2 : √3 < 2 := by nlinarith [sqrt_nonneg 3]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ ↦ hasDerivAt_log_sin (hc θ hθ))
    (ContinuousOn.intervalIntegrable fun θ hθ ↦
      (continuousAt_const.div continuous_cos.continuousAt (hc θ hθ).ne').continuousWithinAt)]
  have : (1 + √3 / 2) / (1 - √3 / 2) = (2 + √3) ^ 2 := by
    rw [div_eq_iff (by linarith)]
    linear_combination (1 + √3 / 2) * h3
  rw [sin_pi_div_three, this, log_pow, sin_zero]
  norm_num
  ring

/-- S = ∫_0^{π/3} {4sin²θ - 2(1/cos θ - cos θ)} dθ = -2log(2 + √3) + √3/2 + 2π/3。 -/
theorem integral_area :
    ∫ θ in 0..π / 3, -(tan θ - 2 * sin θ) * (2 * sin θ) =
      -2 * log (2 + √3) + √3 / 2 + 2 * π / 3 := by
  have hπ : (0 : ℝ) ≤ π / 3 := by positivity
  have hc : ∀ θ ∈ Set.uIcc 0 (π / 3), cos θ ≠ 0 := fun θ hθ ↦
    (cos_pos_of_mem (Set.uIcc_of_le hπ ▸ hθ)).ne'
  have hi : IntervalIntegrable (fun θ ↦ 2 * (1 / cos θ)) volume 0 (π / 3) :=
    ContinuousOn.intervalIntegrable fun θ hθ ↦ (continuousAt_const.mul
      (continuousAt_const.div continuous_cos.continuousAt (hc θ hθ))).continuousWithinAt
  have : ∫ θ in 0..π / 3, -(tan θ - 2 * sin θ) * (2 * sin θ) =
      ∫ θ in 0..π / 3, (4 * sin θ ^ 2 + 2 * cos θ - 2 * (1 / cos θ)) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    have := hc θ hθ
    rw [tan_eq_sin_div_cos]
    field_simp
    linear_combination (-2) * sin_sq_add_cos_sq θ
  rw [this, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) hi,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sq, integral_cos, integral_one_div_cos,
    sin_pi_div_three, cos_pi_div_three, sin_zero]
  ring

/-- (4) L と x 軸で囲まれた部分の面積は -2log(2 + √3) + √3/2 + 2π/3。 -/
theorem part4 (B : Plane) (hB : IsB B) :
    (volume (region B)).toReal = -2 * log (2 + √3) + √3 / 2 + 2 * π / 3 := by
  rw [area_eq_integral hB, integral_area]

namespace Alt.AMGM

/-- k³ = 1/2 のとき，c > 0 に対して 1/c ≥ 3k² - c²（相加平均・相乗平均の関係
c³ + k³ + k³ ≥ 3k²c を c で割ったもの）。 -/
theorem three_mul_sq_sub_sq_le {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (h3 : k ^ 3 = 1 / 2) :
    3 * k ^ 2 - c ^ 2 ≤ 1 / c := by
  rw [le_div_iff₀ hc]
  have : 0 ≤ (c - k) ^ 2 * (c + 2 * k) := by positivity
  linear_combination this + 2 * h3

/-- s ≥ 0，s₀ > 0，s ≠ s₀ のとき s³ - 3s₀²s > -2s₀³（相加平均・相乗平均の関係 s³ + s₀³ + s₀³ ≥ 3s₀²s。
等号は s = s₀ のときだけ）。 -/
theorem neg_two_mul_cube_lt {s s₀ : ℝ} (hs : 0 ≤ s) (hs₀ : 0 < s₀) (hne : s ≠ s₀) :
    -2 * s₀ ^ 3 < s ^ 3 - 3 * s₀ ^ 2 * s := by
  have h : 0 < (s - s₀) ^ 2 := by
    have := sub_ne_zero.2 hne
    positivity
  have : 0 < (s - s₀) ^ 2 * (s + 2 * s₀) := by positivity
  linear_combination this

/-- cos³α = 1/2 のとき，θ ≠ α ならば，c = cos θ，s = sin θ として
y(θ) = s(1/c - 2) ≥ s(3cos²α - c² - 2) = s³ - 3s sin²α > -2sin³α = y(α)。 -/
theorem y_alpha_lt {α θ : ℝ} (hα : α ∈ Set.Icc 0 (π / 3)) (h3 : cos α ^ 3 = 1 / 2)
    (hθ : θ ∈ Set.Icc 0 (π / 3)) (hne : θ ≠ α) :
    tan α - 2 * sin α < tan θ - 2 * sin θ := by
  have hπ := pi_pos
  have hc := cos_pos_of_mem hθ
  have hk := cos_pos_of_mem hα
  have h1 := sin_sq_add_cos_sq θ
  have h2 := sin_sq_add_cos_sq α
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
  have hs₀ : 0 < sin α := by
    refine sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hα.1 ?_) (by linarith [hα.2])
    rintro rfl
    norm_num at h3
  have hsne : sin θ ≠ sin α := fun h ↦
    hne (injOn_sin ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      ⟨by linarith [hα.1], by linarith [hα.2]⟩ h)
  -- y(α) = -2sin³α（1/cos α = 2cos²α）
  have hyα : tan α - 2 * sin α = -2 * sin α ^ 3 := by
    have : tan α = 2 * cos α ^ 2 * sin α := by
      rw [tan_eq_sin_div_cos, div_eq_iff hk.ne']
      linear_combination (-2 * sin α) * h3
    rw [this]
    linear_combination 2 * sin α * h2
  have hy : tan θ = sin θ * (1 / cos θ) := by rw [tan_eq_sin_div_cos, mul_one_div]
  have h₁ := mul_le_mul_of_nonneg_left (three_mul_sq_sub_sq_le hc hk h3) hs
  have h₂ := neg_two_mul_cube_lt hs hs₀ hsne
  rw [hyα, hy]
  calc -2 * sin α ^ 3 < sin θ ^ 3 - 3 * sin α ^ 2 * sin θ := h₂
    _ = sin θ * (3 * cos α ^ 2 - cos θ ^ 2) - 2 * sin θ := by
      linear_combination sin θ * h1 - 3 * sin θ * h2
    _ ≤ sin θ * (1 / cos θ) - 2 * sin θ := by linarith

/-- (3) 別解（相加平均・相乗平均の関係）：L 上で y 座標が最小となる点はただ1つで，その座標は
(1 - 2^{2/3}, -(2^{2/3} - 1)^{3/2})。 -/
theorem part3 (B : Plane) (hB : IsB B) :
    lowest B =
      {!₂[1 - 2 ^ (2 / 3 : ℝ), -((2 : ℝ) ^ (2 / 3 : ℝ) - 1) ^ (3 / 2 : ℝ)]} := by
  obtain ⟨α, hα, h3⟩ := exists_alpha
  exact lowest_eq hB hα h3 fun θ hθ hne ↦ y_alpha_lt hα h3 hθ hne

end Alt.AMGM

namespace Alt.Polar

/-- 極方程式の面積の公式：-π < a ≤ b < π で r = ρ(θ) ≥ 0 が連続のとき，曲線 r = ρ(θ)（a ≤ θ ≤ b）と
2つの半直線 θ = a，θ = b で囲まれた図形の面積は ∫_a^b (1/2)ρ(θ)² dθ。 -/
theorem area_polar {ρ : ℝ → ℝ} {a b : ℝ} (ha : -π < a) (hab : a ≤ b) (hb : b < π)
    (hρ : ContinuousOn ρ (Set.Icc a b)) (hρ₀ : ∀ θ ∈ Set.Icc a b, 0 ≤ ρ θ) :
    (volume {p : ℝ × ℝ | ∃ θ ∈ Set.Icc a b, ∃ r ∈ Set.Icc 0 (ρ θ),
      p = (r * cos θ, r * sin θ)}).toReal = ∫ θ in a..b, 1 / 2 * ρ θ ^ 2 := by
  set S := {p : ℝ × ℝ | ∃ θ ∈ Set.Icc a b, ∃ r ∈ Set.Icc 0 (ρ θ), p = (r * cos θ, r * sin θ)}
  -- S は有界閉集合の連続な像なので可測
  have hS : MeasurableSet S := by
    have hK := NyushiMath.isCompact_between (u := fun _ ↦ (0 : ℝ)) (v := ρ)
      (continuousOn_const (s := Set.Icc a b)) hρ
    have : S = (fun q : ℝ × ℝ ↦ (q.2 * cos q.1, q.2 * sin q.1)) ''
        {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc 0 (ρ p.1)} := by
      ext p
      constructor
      · rintro ⟨θ, hθ, r, hr, rfl⟩
        exact ⟨(θ, r), ⟨hθ, hr⟩, rfl⟩
      · rintro ⟨⟨θ, r⟩, ⟨hθ, hr⟩, rfl⟩
        exact ⟨θ, hθ, r, hr, rfl⟩
    rw [this]
    exact (hK.image (by fun_prop)).isClosed.measurableSet
  -- 極座標の範囲（r > 0，-π < θ < π）では，点が S に入るのは a ≤ θ ≤ b，r ≤ ρ(θ) のとき
  have hmem : ∀ p ∈ polarCoord.target,
      polarCoord.symm p ∈ S ↔ p.2 ∈ Set.Icc a b ∧ p.1 ≤ ρ p.2 := by
    rintro ⟨r, θ⟩ hp
    have hr : 0 < r := hp.1
    constructor
    · rintro ⟨θ', hθ', r', hr', h⟩
      have hr₀ : r' ≠ 0 := by
        rintro rfl
        have h₁ : r * cos θ = 0 := by simpa using congrArg Prod.fst h
        have h₂ : r * sin θ = 0 := by simpa using congrArg Prod.snd h
        have := sin_sq_add_cos_sq θ
        rw [(mul_eq_zero.1 h₁).resolve_left hr.ne', (mul_eq_zero.1 h₂).resolve_left hr.ne'] at this
        norm_num at this
      have hp' : (r', θ') ∈ polarCoord.target :=
        ⟨lt_of_le_of_ne hr'.1 hr₀.symm, by linarith [hθ'.1], by linarith [hθ'.2]⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (polarCoord.symm.injOn hp hp' h)
      exact ⟨hθ', hr'.2⟩
    · rintro ⟨hθ, hr'⟩
      exact ⟨θ, hθ, r, ⟨hr.le, hr'⟩, rfl⟩
  set K : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc a b ∧ 0 < p.1 ∧ p.1 ≤ ρ p.2}
  have hKeq : polarCoord.target ∩ polarCoord.symm ⁻¹' S = K := by
    ext ⟨r, θ⟩
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨((hmem _ hp).1 h).1, hp.1, ((hmem _ hp).1 h).2⟩
    · rintro ⟨hθ, hr, h⟩
      have hp : (r, θ) ∈ polarCoord.target :=
        ⟨hr, by linarith [hθ.1], by linarith [hθ.2]⟩
      exact ⟨hp, (hmem _ hp).2 ⟨hθ, h⟩⟩
  have hK : MeasurableSet K := by
    rw [← hKeq]
    exact polarCoord.open_target.measurableSet.inter
      (hS.preimage continuous_polarCoord_symm.measurable)
  -- θ を止めて r で積分すると ∫_0^{ρ(θ)} r dr = (1/2)ρ(θ)²
  have hin (θ : ℝ) : ∫⁻ r, K.indicator (fun p ↦ ENNReal.ofReal p.1) (r, θ) =
      (Set.Icc a b).indicator (fun θ ↦ ENNReal.ofReal (1 / 2 * ρ θ ^ 2)) θ := by
    by_cases hθ : θ ∈ Set.Icc a b
    · have : (fun r ↦ K.indicator (fun p ↦ ENNReal.ofReal p.1) (r, θ)) =
          (Set.Ioc 0 (ρ θ)).indicator fun r ↦ ENNReal.ofReal r := by
        ext r
        by_cases hr : r ∈ Set.Ioc 0 (ρ θ)
        · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show (r, θ) ∈ K from ⟨hθ, hr⟩)]
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem fun h : (r, θ) ∈ K ↦ hr h.2]
      rw [this, lintegral_indicator measurableSet_Ioc, Set.indicator_of_mem hθ,
        ← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ ↦ x)
          (continuous_id.integrableOn_Ioc (a := 0) (b := ρ θ))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hx.1.le),
        ← intervalIntegral.integral_of_le (hρ₀ θ hθ), integral_id]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hθ]
      simp only [Set.indicator_of_notMem fun h : (_, θ) ∈ K ↦ hθ h.1, lintegral_zero]
  have hint : IntegrableOn (fun θ ↦ 1 / 2 * ρ θ ^ 2) (Set.Icc a b) :=
    (hρ.pow 2).integrableOn_Icc.const_mul _
  have hv : volume S = ENNReal.ofReal (∫ θ in a..b, 1 / 2 * ρ θ ^ 2) := by
    rw [← lintegral_indicator_one hS, ← lintegral_comp_polarCoord_symm]
    have : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • S.indicator 1 (polarCoord.symm p) =
        ∫⁻ p, K.indicator (fun p ↦ ENNReal.ofReal p.1) p := by
      rw [← lintegral_indicator polarCoord.open_target.measurableSet, ← hKeq,
        ← Set.indicator_indicator]
      refine lintegral_congr fun p ↦ congrFun (congrArg _ (funext fun q ↦ ?_)) p
      by_cases h : polarCoord.symm q ∈ S
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.2 h)]
        simp
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt Set.mem_preimage.1 h)]
        simp
    rw [this, Measure.volume_eq_prod, lintegral_prod_symm _
      (Measurable.indicator (by fun_prop) hK).aemeasurable]
    simp only [hin]
    rw [lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun θ ↦ mul_nonneg (by norm_num) (sq_nonneg _))]
  rw [hv, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg hab fun θ _ ↦ by positivity

/-- 囲まれた部分を原点に関して対称に移すと，0 ≤ θ ≤ π/3，0 ≤ r ≤ OQ = 2 - 1/cos θ を満たす点
(r cos θ, r sin θ) の全体になる。 -/
theorem between_eq_preimage_neg {Y : ℝ → ℝ}
    (h : ∀ θ ∈ Set.Icc 0 (π / 3), Y (1 - 2 * cos θ) = tan θ - 2 * sin θ) :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1) 0 ∧ p.2 ∈ Set.Icc (Y p.1) 0} =
      Neg.neg ⁻¹' {p : ℝ × ℝ | ∃ θ ∈ Set.Icc 0 (π / 3), ∃ r ∈ Set.Icc 0 (2 - 1 / cos θ),
        p = (r * cos θ, r * sin θ)} := by
  have hπ := pi_pos
  -- L 上の点は y = x tan φ を満たす
  have hY {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (π / 3)) :
      Y (1 - 2 * cos φ) = (1 - 2 * cos φ) * tan φ := by
    rw [h φ hφ]
    linear_combination 2 * tan_mul_cos (cos_pos_of_mem hφ).ne'
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.neg_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy₁, hy₂⟩
    rw [← image_x] at hx
    obtain ⟨φ, hφ, rfl⟩ := hx
    dsimp only at hy₁ ⊢
    rw [hY hφ] at hy₁
    have hx₀ : 1 - 2 * cos φ ≤ 0 := (image_x ▸ Set.mem_image_of_mem _ hφ :
      (fun θ ↦ 1 - 2 * cos θ) φ ∈ Set.Icc (-1) 0).2
    rcases eq_or_lt_of_le hx₀ with hx | hx
    · rw [hx, zero_mul] at hy₁
      exact ⟨0, ⟨le_rfl, by positivity⟩, 0, ⟨le_rfl, by norm_num⟩, by simp [hx],
        by simp [le_antisymm hy₂ hy₁]⟩
    -- θ は tan θ = y/x となる角で，0 ≤ θ ≤ φ
    have ht₀ : 0 ≤ y / (1 - 2 * cos φ) := div_nonneg_of_nonpos hy₂ hx₀
    have ht₁ : y / (1 - 2 * cos φ) ≤ tan φ := by
      rw [div_le_iff_of_neg hx]
      linarith
    have hθ₀ : 0 ≤ arctan (y / (1 - 2 * cos φ)) := arctan_nonneg.2 ht₀
    have hθ₁ : arctan (y / (1 - 2 * cos φ)) ≤ φ := by
      have := arctan_mono ht₁
      rwa [arctan_tan (by linarith [hφ.1]) (by linarith [hφ.2])] at this
    have ht := tan_arctan (y / (1 - 2 * cos φ))
    set θ := arctan (y / (1 - 2 * cos φ))
    have hθ : θ ∈ Set.Icc 0 (π / 3) := ⟨hθ₀, hθ₁.trans hφ.2⟩
    have hc := cos_pos_of_mem hθ
    have hcc : cos φ ≤ cos θ :=
      strictAntiOn_cos.antitoneOn ⟨hθ₀, by linarith [hθ.2]⟩ ⟨hφ.1, by linarith [hφ.2]⟩ hθ₁
    refine ⟨θ, hθ, -(1 - 2 * cos φ) / cos θ, ⟨div_nonneg (by linarith) hc.le, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hc, sub_mul, one_div_mul_cancel hc.ne']
      linarith
    · rw [div_mul_cancel₀ _ hc.ne']
    · rw [eq_div_iff hx.ne, tan_eq_sin_div_cos] at ht
      rw [← ht]
      ring
  · rintro ⟨θ, hθ, r, ⟨hr₀, hr⟩, hx, hy⟩
    have hc := cos_pos_of_mem hθ
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
    -- r ≤ 2 - 1/cos θ は r cos θ ≤ 2cos θ - 1 と同値
    have hr' : r * cos θ ≤ 2 * cos θ - 1 := by
      have := mul_le_mul_of_nonneg_right hr hc.le
      rwa [sub_mul, one_div_mul_cancel hc.ne'] at this
    have hx' : x ∈ Set.Icc (-1) 0 :=
      ⟨by linarith [cos_le_one θ], by linarith [mul_nonneg hr₀ hc.le]⟩
    refine ⟨hx', ?_, by linarith [mul_nonneg hr₀ hs]⟩
    have hx₀ := hx'.2
    rw [← image_x] at hx'
    obtain ⟨φ, hφ, rfl⟩ := hx'
    dsimp only at hx hx₀ ⊢
    -- cos φ = (1 + r cos θ)/2 ≤ cos θ より θ ≤ φ
    have hθφ : θ ≤ φ := (strictAntiOn_cos.le_iff_ge ⟨hφ.1, by linarith [hφ.2]⟩
      ⟨hθ.1, by linarith [hθ.2]⟩).1 (by linarith)
    have ht : tan θ ≤ tan φ := strictMonoOn_tan.monotoneOn
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩ hθφ
    rw [hY hφ]
    calc (1 - 2 * cos φ) * tan φ ≤ (1 - 2 * cos φ) * tan θ :=
          mul_le_mul_of_nonpos_left ht hx₀
      _ = y := by linear_combination (-tan θ) * hx + hy - r * tan_mul_cos hc.ne'

/-- ∫_0^{π/3} (1/2)(2 - 1/cos θ)² dθ = ∫_0^{π/3} {2 - 2/cos θ + 1/(2cos²θ)} dθ
= 2π/3 - 2log(2 + √3) + √3/2。 -/
theorem integral_polar :
    ∫ θ in 0..π / 3, 1 / 2 * (2 - 1 / cos θ) ^ 2 =
      -2 * log (2 + √3) + √3 / 2 + 2 * π / 3 := by
  have hc : ∀ θ ∈ Set.uIcc 0 (π / 3), cos θ ≠ 0 := fun θ hθ ↦
    (cos_pos_of_mem (Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 3) ▸ hθ)).ne'
  have hi : ContinuousOn (fun θ ↦ 1 / cos θ) (Set.uIcc 0 (π / 3)) :=
    continuousOn_const.div continuous_cos.continuousOn hc
  have hi2 : ContinuousOn (fun θ ↦ 1 / cos θ ^ 2) (Set.uIcc 0 (π / 3)) :=
    continuousOn_const.div (by fun_prop) fun θ hθ ↦ pow_ne_zero 2 (hc θ hθ)
  have htan : ∫ θ in 0..π / 3, 1 / cos θ ^ 2 = √3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ ↦ hasDerivAt_tan (hc θ hθ))
      hi2.intervalIntegrable, tan_pi_div_three, tan_zero, sub_zero]
  have (θ : ℝ) : 1 / 2 * (2 - 1 / cos θ) ^ 2 =
      2 - 2 * (1 / cos θ) + 1 / 2 * (1 / cos θ ^ 2) := by ring
  have hi' : IntervalIntegrable (fun θ ↦ 2 * (1 / cos θ)) volume 0 (π / 3) :=
    hi.intervalIntegrable.const_mul 2
  have hi2' : IntervalIntegrable (fun θ ↦ 1 / 2 * (1 / cos θ ^ 2)) volume 0 (π / 3) :=
    hi2.intervalIntegrable.const_mul _
  simp only [this]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub hi') hi2',
    intervalIntegral.integral_sub intervalIntegrable_const hi',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, htan,
    integral_one_div_cos, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- (4) 別解（極座標）：L と x 軸で囲まれた部分の面積は -2log(2 + √3) + √3/2 + 2π/3。 -/
theorem part4 (B : Plane) (hB : IsB B) :
    (volume (region B)).toReal = -2 * log (2 + √3) + √3 / 2 + 2 * π / 3 := by
  obtain ⟨Y, hY, h⟩ := exists_graph
  have hπ := pi_pos
  rw [← NyushiMath.volume_preimage_toLp_fin_two, preimage_region hB hY h,
    between_eq_preimage_neg h, Measure.measure_preimage_neg,
    area_polar (by linarith) (by linarith) (by linarith) ?_ fun θ hθ ↦ ?_, integral_polar]
  · exact continuousOn_const.sub (continuousOn_const.div continuous_cos.continuousOn
      fun θ hθ ↦ (cos_pos_of_mem hθ).ne')
  · -- 0 ≤ θ ≤ π/3 で 1/cos θ ≤ 2
    have hc : 1 / 2 ≤ cos θ := by
      rw [← cos_pi_div_three]
      exact strictAntiOn_cos.antitoneOn ⟨hθ.1, by linarith [hθ.2]⟩
        ⟨by linarith, by linarith⟩ hθ.2
    have := one_div_le_one_div_of_le (by norm_num) hc
    rw [one_div_one_div] at this
    linarith

end Alt.Polar

end NyushiMath.ShigaMed.Y2025.Medicine.Problem02
