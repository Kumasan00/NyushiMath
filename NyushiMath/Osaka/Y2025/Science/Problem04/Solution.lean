module

public import Mathlib

/-!
# 大阪大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Science.Problem04

open Filter Topology Real

/-- 0 < a, 0 < b のとき，a と b の間の x は正。 -/
theorem pos_of_mem_uIcc {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Set.uIcc a b) : 0 < x :=
  lt_of_lt_of_le (lt_min ha hb) hx.1

/-- 0 < a, 0 < b のとき，連続関数 h について h(x)/x は a から b まで積分可能。 -/
theorem intervalIntegrable_div {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : IntervalIntegrable (fun x ↦ h x / x) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable <| hh.continuousOn.div continuousOn_id
    fun _ hx ↦ (pos_of_mem_uIcc ha hb hx).ne'

/-- 0 < a, 0 < b のとき，連続関数 h について h(x)/x² は a から b まで積分可能。 -/
theorem intervalIntegrable_div_sq {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : IntervalIntegrable (fun x ↦ h x / x ^ 2) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable <| hh.continuousOn.div (by fun_prop)
    fun x hx ↦ pow_ne_zero 2 (pos_of_mem_uIcc ha hb hx).ne'

/-- t > 0 のとき ∫_t^{2t} 1/x² dx = 1/(2t)。 -/
theorem integral_one_div_sq {t : ℝ} (ht : 0 < t) : ∫ x in t..2 * t, 1 / x ^ 2 = 1 / (2 * t) := by
  have hd : ∀ x ∈ Set.uIcc t (2 * t), HasDerivAt (fun x ↦ -x⁻¹) (1 / x ^ 2) x := by
    intro x hx
    convert (hasDerivAt_inv (pos_of_mem_uIcc ht (by linarith) hx).ne').neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_div_sq continuous_const ht (by linarith))]
  field_simp
  ring

/-- t > 0 のとき |∫_t^{2t} (sin x)/x² dx| ≤ ∫_t^{2t} 1/x² dx = 1/(2t)。 -/
theorem abs_integral_sin_div_sq_le {t : ℝ} (ht : 0 < t) :
    |∫ x in t..2 * t, sin x / x ^ 2| ≤ 1 / (2 * t) := by
  have hle : t ≤ 2 * t := by linarith
  rw [← integral_one_div_sq ht]
  refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
  apply intervalIntegral.integral_mono_on hle
  · exact (intervalIntegrable_div_sq continuous_sin ht (by linarith)).abs
  · exact intervalIntegrable_div_sq continuous_const ht (by linarith)
  · intro x hx
    have hx0 : 0 < x ^ 2 := pow_pos (by linarith [hx.1]) 2
    rw [abs_div, abs_of_pos hx0]
    exact div_le_div_of_nonneg_right (abs_sin_le_one x) hx0.le

/-- (1) t > 0 のとき -1/t < ∫_t^{2t} (sin x)/x² dx < 1/t。 -/
theorem part1 (t : ℝ) (ht : 0 < t) :
    -1 / t < ∫ x in t..2 * t, sin x / x ^ 2 ∧ ∫ x in t..2 * t, sin x / x ^ 2 < 1 / t := by
  have h := abs_le.1 (abs_integral_sin_div_sq_le ht)
  have hlt : 1 / (2 * t) < 1 / t := one_div_lt_one_div_of_lt ht (by linarith)
  constructor
  · rw [neg_div]
    linarith [h.1]
  · linarith [h.2]

/-- 部分積分により ∫_t^{2t} (cos x)/x dx = sin 2t/(2t) - sin t/t + ∫_t^{2t} (sin x)/x² dx。 -/
theorem integral_cos_div_eq {t : ℝ} (ht : 0 < t) :
    ∫ x in t..2 * t, cos x / x =
      sin (2 * t) / (2 * t) - sin t / t + ∫ x in t..2 * t, sin x / x ^ 2 := by
  have h2t : 0 < 2 * t := by linarith
  have hu : ∀ x ∈ Set.uIcc t (2 * t), HasDerivAt (fun x ↦ x⁻¹) (-(x ^ 2)⁻¹) x :=
    fun x hx ↦ hasDerivAt_inv (pos_of_mem_uIcc ht h2t hx).ne'
  have hv : ∀ x ∈ Set.uIcc t (2 * t), HasDerivAt sin (cos x) x := fun x _ ↦ hasDerivAt_sin x
  have hu' : IntervalIntegrable (fun x ↦ -(x ^ 2)⁻¹) MeasureTheory.volume t (2 * t) := by
    have e : (fun x : ℝ ↦ -(x ^ 2)⁻¹) = fun x ↦ (fun _ ↦ (-1 : ℝ)) x / x ^ 2 := by
      funext x
      ring
    rw [e]
    exact intervalIntegrable_div_sq continuous_const ht h2t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'
    (continuous_cos.intervalIntegrable _ _)
  have e1 : (fun x ↦ cos x / x) = fun x ↦ x⁻¹ * cos x := by
    funext x
    rw [div_eq_inv_mul]
  have e2 : ∫ x in t..2 * t, -(x ^ 2)⁻¹ * sin x = -∫ x in t..2 * t, sin x / x ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext x
    ring
  rw [e1, h, e2]
  ring

/-- t > 0 のとき |∫_t^{2t} (cos x)/x dx| ≤ 1/(2t) + 1/t + 1/(2t) = 2/t。 -/
theorem abs_integral_cos_div_le {t : ℝ} (ht : 0 < t) :
    |∫ x in t..2 * t, cos x / x| ≤ 2 / t := by
  have h2t : 0 < 2 * t := by linarith
  have h1 : |sin (2 * t) / (2 * t)| ≤ 1 / (2 * t) := by
    rw [abs_div, abs_of_pos h2t]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) h2t.le
  have h2 : |sin t / t| ≤ 1 / t := by
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) ht.le
  have h3 := abs_integral_sin_div_sq_le ht
  rw [integral_cos_div_eq ht]
  calc _ ≤ |sin (2 * t) / (2 * t) - sin t / t| + |∫ x in t..2 * t, sin x / x ^ 2| :=
        abs_add_le _ _
    _ ≤ |sin (2 * t) / (2 * t)| + |sin t / t| + |∫ x in t..2 * t, sin x / x ^ 2| := by
        gcongr
        exact abs_sub _ _
    _ ≤ 1 / (2 * t) + 1 / t + 1 / (2 * t) := by gcongr
    _ = 2 / t := by field_simp; ring

/-- (2) t → ∞ のとき ∫_t^{2t} (cos x)/x dx → 0。 -/
theorem part2 : Tendsto (fun t : ℝ ↦ ∫ x in t..2 * t, cos x / x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  exact abs_integral_cos_div_le ht

/-- (3) の関数 f(x) = sin(3x/2) sin(x/2)。 -/
noncomputable def f (x : ℝ) : ℝ := sin (3 * x / 2) * sin (x / 2)

/-- 積和の公式より f(x) = -(1/2) cos 2x + (1/2) cos x。 -/
theorem f_eq (x : ℝ) : f x = -(1 / 2) * cos (2 * x) + 1 / 2 * cos x := by
  have h1 : cos (2 * x) = cos (3 * x / 2 + x / 2) := by congr 1; ring
  have h2 : cos x = cos (3 * x / 2 - x / 2) := by congr 1; ring
  rw [f, h1, h2, cos_add, cos_sub]
  ring

/-- 置換 u = 2x により ∫_1^t (cos 2x)/x dx = ∫_2^{2t} (cos u)/u du。 -/
theorem integral_cos_two_mul_div (t : ℝ) :
    ∫ x in (1 : ℝ)..t, cos (2 * x) / x = ∫ x in (2 : ℝ)..2 * t, cos x / x := by
  have e : (fun x ↦ cos (2 * x) / x) = fun x ↦ 2 * (cos (2 * x) / (2 * x)) := by
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x ↦ cos x / x) two_ne_zero]
  simp

/-- t ≥ 1 のとき ∫_1^t f(x)/x dx = (1/2) ∫_1^2 (cos x)/x dx - (1/2) ∫_t^{2t} (cos x)/x dx。 -/
theorem integral_f_div_eq {t : ℝ} (ht : 1 ≤ t) :
    ∫ x in (1 : ℝ)..t, f x / x =
      1 / 2 * (∫ x in (1 : ℝ)..2, cos x / x) - 1 / 2 * ∫ x in t..2 * t, cos x / x := by
  have ht0 : 0 < t := by linarith
  have h2t : 0 < 2 * t := by linarith
  have e : (fun x ↦ f x / x) =
      fun x ↦ -(1 / 2) * (cos (2 * x) / x) + 1 / 2 * (cos x / x) := by
    funext x
    rw [f_eq]
    ring
  have hi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :=
    intervalIntegrable_div continuous_cos ha hb
  rw [e, intervalIntegral.integral_add
    ((intervalIntegrable_div (by fun_prop) one_pos ht0).const_mul _)
    ((hi 1 t one_pos ht0).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_two_mul_div]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 1 2 one_pos two_pos)
    (hi 2 (2 * t) two_pos h2t)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 1 t one_pos ht0)
    (hi t (2 * t) ht0 h2t)
  linarith

/-- (3) t → ∞ のとき ∫_1^t f(x)/x dx → (1/2) ∫_1^2 (cos x)/x dx。 -/
theorem part3 :
    Tendsto (fun t : ℝ ↦ ∫ x in (1 : ℝ)..t, f x / x) atTop
      (𝓝 (1 / 2 * ∫ x in (1 : ℝ)..2, cos x / x)) := by
  have h := (tendsto_const_nhds (x := 1 / 2 * ∫ x in (1 : ℝ)..2, cos x / x)).sub
    (part2.const_mul (1 / 2))
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact (integral_f_div_eq ht).symm

end NyushiMath.Osaka.Y2025.Science.Problem04
