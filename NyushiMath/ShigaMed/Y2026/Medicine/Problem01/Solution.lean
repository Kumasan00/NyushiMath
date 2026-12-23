module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 滋賀医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2026.Medicine.Problem01

open MeasureTheory

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 問題の設定：A，B，C は三角形の頂点（同一直線上にない）で，AB < AC，BC = 3，
△ABC の面積は 2√2，辺 BC の中点 M について AM = √17/2。 -/
def Setting (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist A B < dist A C ∧ dist B C = 3 ∧
    (volume (convexHull ℝ {A, B, C})).toReal = 2 * √2 ∧
    dist A (midpoint ℝ B C) = √17 / 2

/-- 頂点 P から向かい合う辺 QR またはその延長に下ろした垂線（P を通り QR に垂直な直線）。 -/
def perpendicular (P Q R : Plane) : Set Plane := {X | inner ℝ (X - P) (R - Q) = 0}

/-- H は △ABC の垂心：3つの頂点から向かい合う辺またはその延長に下ろした垂線が交わる点。 -/
def IsOrthocenter (A B C H : Plane) : Prop :=
  H ∈ perpendicular A B C ∧ H ∈ perpendicular B C A ∧ H ∈ perpendicular C A B

/-- 設定を満たす三角形 ABC は存在する。 -/
theorem exists_setting : ∃ A B C, Setting A B C := by
  -- B を原点，C(3, 0) とし，A(2/3, 4√2/3) をとる。
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨!₂[2 / 3, 4 * √2 / 3], !₂[0, 0], !₂[3, 0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((0 : ℝ) - 2 / 3) * (0 - 4 * √2 / 3) - (0 - 4 * √2 / 3) * (3 - 2 / 3) = 4 * √2 by ring]
    positivity
  · rw [NyushiMath.vec_dist_fin_two, NyushiMath.vec_dist_fin_two]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  · rw [NyushiMath.vec_dist_fin_two, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    norm_num
  · rw [NyushiMath.area_triangle_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show ((0 : ℝ) - 2 / 3) * (0 - 4 * √2 / 3) - (3 - 2 / 3) * (0 - 4 * √2 / 3) = 4 * √2 by ring,
      abs_of_pos (by positivity)]
    ring
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two,
      show √(17 : ℝ) / 2 = √(17 / 4) by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
    congr 1
    simp only [Real.dist_eq, sq_abs, midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, invOf_eq_inv]
    linear_combination 16 / 9 * h2

/-- BC = 3 より |AB→|² - 2AB→·AC→ + |AC→|² = 9。 -/
theorem norm_sq_sub_inner {A B C : Plane} (h : Setting A B C) :
    ‖B - A‖ ^ 2 - 2 * inner ℝ (B - A) (C - A) + ‖C - A‖ ^ 2 = 9 := by
  obtain ⟨-, -, hBC, -, -⟩ := h
  rw [← norm_sub_sq_real, sub_sub_sub_cancel_right, ← dist_eq_norm, hBC]
  norm_num

/-- AM→ = (AB→ + AC→)/2 と AM = √17/2 より |AB→|² + 2AB→·AC→ + |AC→|² = 17。 -/
theorem norm_sq_add_inner {A B C : Plane} (h : Setting A B C) :
    ‖B - A‖ ^ 2 + 2 * inner ℝ (B - A) (C - A) + ‖C - A‖ ^ 2 = 17 := by
  obtain ⟨-, -, -, -, hAM⟩ := h
  have hM : (B - A) + (C - A) = (2 : ℝ) • (midpoint ℝ B C - A) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [← norm_add_sq_real, hM, norm_smul, ← dist_eq_norm, dist_comm, hAM, Real.norm_two,
    mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.sq_sqrt (by norm_num)]

/-- (1) AB→ · AC→ = 2。 -/
theorem part1 {A B C : Plane} (h : Setting A B C) : inner ℝ (B - A) (C - A) = 2 := by
  linarith [norm_sq_sub_inner h, norm_sq_add_inner h]

/-- △ABC の面積が 2√2 であることより |AB→|²|AC→|² - (AB→·AC→)² = 32。 -/
theorem norm_sq_mul_norm_sq_sub_inner_sq {A B C : Plane} (h : Setting A B C) :
    ‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - inner ℝ (B - A) (C - A) ^ 2 = 32 := by
  obtain ⟨-, -, -, hS, -⟩ := h
  rw [NyushiMath.area_triangle_inner] at hS
  have hS' : √(‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - inner ℝ (B - A) (C - A) ^ 2) = 4 * √2 := by
    linarith
  -- 右辺は正なので，根号の中は右辺の2乗に等しい。
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)] at hS'
  rw [← hS', mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- (2) AB = 2，AC = 3。 -/
theorem part2 {A B C : Plane} (h : Setting A B C) : dist A B = 2 ∧ dist A C = 3 := by
  have h₁ := norm_sq_sub_inner h
  have h₂ := norm_sq_mul_norm_sq_sub_inner_sq h
  rw [part1 h] at h₁ h₂
  have hlt := h.2.1
  rw [dist_comm A B, dist_comm A C, dist_eq_norm, dist_eq_norm] at hlt ⊢
  have hlt' : ‖B - A‖ ^ 2 < ‖C - A‖ ^ 2 := by gcongr
  -- |AB→|² + |AC→|² = 13，|AB→|²|AC→|² = 36 なので，|AB→|² は (x - 4)(x - 9) = 0 の解。
  have hq : (‖B - A‖ ^ 2 - 4) * (‖B - A‖ ^ 2 - 9) = 0 := by
    linear_combination ‖B - A‖ ^ 2 * h₁ - h₂
  have hb : ‖B - A‖ ^ 2 = 4 := by
    rcases mul_eq_zero.1 hq with h4 | h9 <;> linarith
  have hc : ‖C - A‖ ^ 2 = 9 := by linarith
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hb]
    norm_num
  · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hc]
    norm_num

/-- 平面 ABC 上の点 H について，AH→ = s AB→ + t AC→ と表せる。 -/
theorem exists_sub_eq {A B C : Plane} (h : AffineIndependent ℝ ![A, B, C]) (H : Plane) :
    ∃ s t : ℝ, H - A = s • (B - A) + t • (C - A) := by
  have htop : affineSpan ℝ {A, B, C} = (⊤ : AffineSubspace ℝ Plane) := by
    have := h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.singleton_union, Set.singleton_union] at this
  exact NyushiMath.mem_affineSpan_iff_exists_vsub_eq.1 (htop ▸ AffineSubspace.mem_top ℝ _ H)

/-- H が垂心 ⟺ AH→·AB→ = AB→·AC→ かつ AH→·AC→ = AB→·AC→
（CH ⊥ AB と BH ⊥ AC から AH ⊥ BC が出る）。 -/
theorem isOrthocenter_iff {A B C H : Plane} :
    IsOrthocenter A B C H ↔
      inner ℝ (H - A) (B - A) = inner ℝ (B - A) (C - A) ∧
        inner ℝ (H - A) (C - A) = inner ℝ (B - A) (C - A) := by
  have e₁ : inner ℝ (H - A) (C - B) = inner ℝ (H - A) (C - A) - inner ℝ (H - A) (B - A) := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have e₂ : inner ℝ (H - B) (A - C) = inner ℝ (B - A) (C - A) - inner ℝ (H - A) (C - A) := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right, ← inner_neg_neg, neg_sub, neg_sub]
  have e₃ : inner ℝ (H - C) (B - A) = inner ℝ (H - A) (B - A) - inner ℝ (B - A) (C - A) := by
    rw [real_inner_comm (C - A) (B - A), ← inner_sub_left, sub_sub_sub_cancel_right]
  simp only [IsOrthocenter, perpendicular, Set.mem_ofPred_eq, e₁, e₂, e₃]
  constructor
  · rintro ⟨-, h₂, h₃⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- AH→ = s AB→ + t AC→ とおくと，AH→·AB→ = 4s + 2t，AH→·AC→ = 2s + 9t。 -/
theorem inner_of_sub_eq {A B C H : Plane} (h : Setting A B C) {s t : ℝ}
    (hH : H - A = s • (B - A) + t • (C - A)) :
    inner ℝ (H - A) (B - A) = 4 * s + 2 * t ∧ inner ℝ (H - A) (C - A) = 2 * s + 9 * t := by
  obtain ⟨hb, hc⟩ := part2 h
  rw [dist_comm, dist_eq_norm] at hb hc
  rw [hH, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm (B - A) (C - A), part1 h,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hb, hc]
  constructor <;> ring

/-- (3) H が △ABC の垂心であることは AH→ = (7/16)AB→ + (1/8)AC→ と同値
（垂心はただ1つ存在し，この式で表される）。 -/
theorem part3 {A B C : Plane} (h : Setting A B C) (H : Plane) :
    IsOrthocenter A B C H ↔ H - A = (7 / 16 : ℝ) • (B - A) + (1 / 8 : ℝ) • (C - A) := by
  rw [isOrthocenter_iff, part1 h]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨s, t, hH⟩ := exists_sub_eq h.1 H
    obtain ⟨e₁, e₂⟩ := inner_of_sub_eq h hH
    -- 4s + 2t = 2，2s + 9t = 2 を解く。
    have hs : s = 7 / 16 := by linarith
    have ht : t = 1 / 8 := by linarith
    rw [hH, hs, ht]
  · intro hH
    obtain ⟨e₁, e₂⟩ := inner_of_sub_eq h hH
    rw [e₁, e₂]
    norm_num

namespace Alt.Median

open EuclideanGeometry in
/-- (1) 別解（中線定理と余弦定理）：AB→ · AC→ = 2。 -/
theorem part1 {A B C : Plane} (h : Setting A B C) : inner ℝ (B - A) (C - A) = 2 := by
  obtain ⟨-, -, hBC, -, hAM⟩ := h
  -- 中線定理 AB² + AC² = 2(AM² + BM²) より AB² + AC² = 13。
  have hsum : dist A B ^ 2 + dist A C ^ 2 = 13 := by
    rw [dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq, hAM, hBC, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  -- 余弦定理 BC² = AB² + AC² - 2 AB · AC cos A。
  have hcos := law_cos B A C
  rw [hBC, dist_comm B A, dist_comm C A] at hcos
  have hinner : inner ℝ (B - A) (C - A) = dist A B * dist A C * Real.cos (∠ B A C) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, dist_comm A B, dist_comm A C,
      dist_eq_norm, dist_eq_norm, mul_comm, InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  rw [hinner]
  linarith

end Alt.Median

namespace Alt.Angle

open EuclideanGeometry

/-- θ = ∠BAC とおくと，AB→·AC→ = 2 より AB · AC cos θ = 2。 -/
theorem dist_mul_dist_mul_cos {A B C : Plane} (h : Setting A B C) :
    dist A B * dist A C * Real.cos (∠ B A C) = 2 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, dist_comm A B, dist_comm A C,
    dist_eq_norm, dist_eq_norm, mul_comm, InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    Problem01.part1 h]

/-- θ = ∠BAC とおくと，面積の公式と内積から tan θ = 2√2 となり，cos θ = 1/3。 -/
theorem cos_angle_eq {A B C : Plane} (h : Setting A B C) : Real.cos (∠ B A C) = 1 / 3 := by
  have hc := dist_mul_dist_mul_cos h
  have hs := h.2.2.2.1
  rw [NyushiMath.area_triangle_sin] at hs
  -- AB · AC ≧ 0，AB · AC cos θ = 2 > 0 より cos θ > 0。
  have hpos : 0 < Real.cos (∠ B A C) :=
    pos_of_mul_pos_right (hc ▸ two_pos) (by positivity)
  -- AB · AC = 2 / cos θ = 4√2 / sin θ より tan θ = 2√2。
  have htan : Real.tan (∠ B A C) = 2 * √2 := by
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hpos.ne']
    linear_combination Real.cos (∠ B A C) * hs - Real.sin (∠ B A C) / 2 * hc
  -- cos²θ = 1/(1 + tan²θ) = 1/9。
  have hsq := Real.inv_one_add_tan_sq hpos.ne'
  rw [htan, mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  rw [← sq_eq_sq₀ hpos.le (by norm_num), ← hsq]
  norm_num

/-- (2) 別解（なす角）：AB = 2，AC = 3。 -/
theorem part2 {A B C : Plane} (h : Setting A B C) : dist A B = 2 ∧ dist A C = 3 := by
  have hmul : dist A B * dist A C = 6 := by
    have := dist_mul_dist_mul_cos h
    rw [cos_angle_eq h] at this
    linarith
  have hsub := norm_sq_sub_inner h
  rw [Problem01.part1 h, ← dist_eq_norm, ← dist_eq_norm, dist_comm B A, dist_comm C A] at hsub
  -- (AB + AC)² = 13 + 2 · 6 = 25 より AB + AC = 5。
  have hadd : dist A B + dist A C = 5 := by
    rw [← sq_eq_sq₀ (by positivity) (by norm_num)]
    linear_combination hsub + 2 * hmul
  -- AB，AC は t² - 5t + 6 = 0 の2解で，AB < AC。
  have hq : (dist A B - 2) * (dist A B - 3) = 0 := by
    linear_combination dist A B * hadd - hmul
  have hlt := h.2.1
  rcases mul_eq_zero.1 hq with h2 | h3
  · constructor <;> linarith
  · linarith

end Alt.Angle

end NyushiMath.ShigaMed.Y2026.Medicine.Problem01
