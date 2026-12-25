module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.LateMedicine.Problem02

open Filter Topology Real

/-- 関数 f(x) = x(log|x|)²（x ≠ 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := x * log |x| ^ 2

/-- x > 0 での g(x) = 3/∛x + log x の導関数は (∛x - 1)/(x∛x)。 -/
theorem hasDerivAt_g {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ 3 / x ^ (1 / 3 : ℝ) + log x)
      ((x ^ (1 / 3 : ℝ) - 1) / (x * x ^ (1 / 3 : ℝ))) x := by
  have hr : 0 < x ^ (1 / 3 : ℝ) := rpow_pos_of_pos hx _
  have h := (((hasDerivAt_rpow_const (p := 1 / 3) (Or.inl hx.ne')).fun_inv hr.ne').const_mul
    3).add (hasDerivAt_log hx.ne')
  simp only [← div_eq_mul_inv] at h
  refine h.congr_deriv ?_
  rw [rpow_sub_one hx.ne']
  field_simp
  ring

/-- g(x) = 3/∛x + log x は 0 < x ≤ 1 で単調に減少する。 -/
theorem antitoneOn_g : AntitoneOn (fun x ↦ 3 / x ^ (1 / 3 : ℝ) + log x) (Set.Ioc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
    (fun x hx ↦ (hasDerivAt_g hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_g (interior_subset hx).1).hasDerivWithinAt) fun x hx ↦ ?_
  obtain ⟨h0, h1⟩ := interior_subset hx
  have := rpow_le_one h0.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith)
    (mul_pos h0 (rpow_pos_of_pos h0 _)).le

/-- (1) 0 < x ≤ 1 のとき |log x| < 3/∛x。 -/
theorem part1 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : |log x| < 3 / x ^ (1 / 3 : ℝ) := by
  have h : 3 / (1 : ℝ) ^ (1 / 3 : ℝ) + log 1 ≤ 3 / x ^ (1 / 3 : ℝ) + log x :=
    antitoneOn_g ⟨hx0, hx1⟩ ⟨one_pos, le_rfl⟩ hx1
  rw [one_rpow, log_one] at h
  rw [abs_of_nonpos (log_nonpos hx0.le hx1)]
  linarith

/-- (1) から，0 < |x| ≤ 1 のとき |f(x)| ≤ 9∛|x|。 -/
theorem abs_f_le {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) : |f x| ≤ 9 * |x| ^ (1 / 3 : ℝ) := by
  have h0 : 0 < |x| := abs_pos.2 hx0
  have hr : 0 < |x| ^ (1 / 3 : ℝ) := rpow_pos_of_pos h0 _
  have hc : |x| = (|x| ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [← rpow_mul_natCast h0.le]; norm_num
  calc |f x| = |x| * |(log |x|)| ^ 2 := by rw [f, abs_mul, abs_pow]
    _ ≤ |x| * (3 / |x| ^ (1 / 3 : ℝ)) ^ 2 := by gcongr; exact (part1 h0 hx1).le
    _ = (|x| ^ (1 / 3 : ℝ)) ^ 3 * (3 / |x| ^ (1 / 3 : ℝ)) ^ 2 := by rw [← hc]
    _ = 9 * |x| ^ (1 / 3 : ℝ) := by field_simp; norm_num

/-- (2) x → 0 のとき f(x) の極限値は 0。 -/
theorem part2 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ 9 * |x| ^ (1 / 3 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous fun x : ℝ ↦ 9 * |x| ^ (1 / 3 : ℝ) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num))
    have h0 := h.tendsto 0
    rw [abs_zero, zero_rpow (by norm_num), mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| < 1 :=
    nhdsWithin_le_nhds (continuous_abs.tendsto' 0 0 abs_zero |>.eventually_lt_const one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
  exact abs_f_le hx0 hx.le

/-- x < -1 のとき，-1/log|x| は 1/f(x) の原始関数。 -/
theorem hasDerivAt_neg_one_div_log {x : ℝ} (hx : x < -1) :
    HasDerivAt (fun x ↦ -(1 / log |x|)) (1 / f x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hl : 0 < log |x| := log_pos (by rw [abs_of_neg (by linarith)]; linarith)
  have hd : HasDerivAt (fun x ↦ log |x|) x⁻¹ x := by
    simpa only [log_abs] using hasDerivAt_log hx0
  simp only [one_div]
  refine (hd.fun_inv hl.ne').fun_neg.congr_deriv ?_
  rw [f]
  field_simp

/-- t ≤ -2 のとき ∫ₜ⁻² dx/f(x) = 1/log|t| - 1/log 2。 -/
theorem integral_one_div_f {t : ℝ} (ht : t ≤ -2) :
    ∫ x in t..(-2), 1 / f x = 1 / log |t| - 1 / log 2 := by
  have hlt : ∀ x ∈ Set.uIcc t (-2), x < -1 := fun x hx ↦ by
    rw [Set.uIcc_of_le ht] at hx; linarith [hx.2]
  have hc : ContinuousOn (fun x ↦ 1 / f x) (Set.uIcc t (-2)) := by
    intro x hx
    have h := hlt x hx
    have ha : 1 < |x| := by rw [abs_of_neg (by linarith)]; linarith
    refine ContinuousAt.continuousWithinAt (continuousAt_const.div ?_ ?_)
    · exact continuousAt_id.mul ((continuous_abs.continuousAt.log (by linarith)).pow 2)
    · exact mul_ne_zero (by linarith) (pow_ne_zero 2 (log_pos ha).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_neg_one_div_log (hlt x hx)) hc.intervalIntegrable,
    abs_neg, abs_of_pos two_pos]
  ring

/-- (3) t → -∞ のとき ∫ₜ⁻² dx/f(x) の極限値は -1/log 2。 -/
theorem part3 : Tendsto (fun t ↦ ∫ x in t..(-2), 1 / f x) atBot (𝓝 (-(1 / log 2))) := by
  have h : Tendsto (fun t : ℝ ↦ 1 / log |t| - 1 / log 2) atBot (𝓝 (0 - 1 / log 2)) :=
    ((tendsto_log_atTop.comp tendsto_abs_atBot_atTop).const_div_atTop 1).sub_const _
  rw [zero_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot (-2)] with t ht
  exact (integral_one_div_f ht).symm

namespace Alt.LogLeSubOne

/-- (1) 別解（log y ≤ y - 1）：y = 1/∛x とおくと，|log x| = 3 log y ≤ 3(y - 1) < 3y。 -/
theorem part1 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : |log x| < 3 / x ^ (1 / 3 : ℝ) := by
  have hr : 0 < x ^ (1 / 3 : ℝ) := rpow_pos_of_pos hx0 _
  have h := log_le_sub_one_of_pos (one_div_pos.2 hr)
  rw [one_div (x ^ _), log_inv, log_rpow hx0] at h
  rw [abs_of_nonpos (log_nonpos hx0.le hx1), div_eq_mul_inv]
  linarith

end Alt.LogLeSubOne

namespace Alt.LogMulRpow

/-- (2) 別解（u → +0 のとき u^r log u → 0）：|f(x)| = (√|x| log|x|)² で，√|x| log|x| → 0。 -/
theorem part2 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1 / 2) (by norm_num)).comp
    tendsto_abs_nhdsNE_zero).pow 2
  rw [zero_pow two_ne_zero] at h
  refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun x _ ↦ le_of_eq ?_) h
  rw [Function.comp_apply, mul_pow, ← rpow_mul_natCast (abs_nonneg x), f, norm_mul, norm_pow,
    norm_eq_abs, norm_eq_abs, sq_abs]
  norm_num
  ring

end Alt.LogMulRpow

end NyushiMath.OMPU.Y2026.LateMedicine.Problem02
