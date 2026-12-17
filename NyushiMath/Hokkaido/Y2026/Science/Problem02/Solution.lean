module

public import Mathlib

/-!
# 北海道大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem02

open Filter Real Topology

/-- 関数 f(x) = ∫_0^x {sin(x - t) - t/4}² dt。 -/
noncomputable def f (x : ℝ) : ℝ := ∫ t in 0..x, (sin (x - t) - t / 4) ^ 2

/-- t で微分すると (cos(x - t))' = sin(x - t)。 -/
theorem hasDerivAt_cos_sub (x t : ℝ) :
    HasDerivAt (fun t ↦ cos (x - t)) (sin (x - t)) t := by
  simpa using ((hasDerivAt_id t).const_sub x).cos

/-- ∫_0^x cos(x - t) dt = sin x。 -/
theorem integral_cos_sub (x : ℝ) : ∫ t in 0..x, cos (x - t) = sin x := by
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ cos t) x, integral_cos]
  simp

/-- (1) ∫_0^x t sin(x - t) dt = x - sin x。 -/
theorem part1 (x : ℝ) : ∫ t in 0..x, t * sin (x - t) = x - sin x := by
  -- 部分積分：∫ t sin(x - t) dt = [t cos(x - t)] - ∫ cos(x - t) dt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun t ↦ t) (u' := fun _ ↦ 1)
    (v := fun t ↦ cos (x - t)) (v' := fun t ↦ sin (x - t))
    (fun t _ ↦ hasDerivAt_id t) (fun t _ ↦ hasDerivAt_cos_sub x t) intervalIntegrable_const
    ((by fun_prop : Continuous fun t ↦ sin (x - t)).intervalIntegrable _ _)]
  simp only [one_mul, integral_cos_sub, sub_self, cos_zero]
  ring

/-- 被積分関数を展開して
f(x) = ∫_0^x sin²(x - t) dt - (1/2)∫_0^x t sin(x - t) dt + (1/16)∫_0^x t² dt。 -/
theorem f_eq_integrals (x : ℝ) :
    f x = (∫ t in 0..x, sin (x - t) ^ 2) - 1 / 2 * (∫ t in 0..x, t * sin (x - t)) +
      1 / 16 * ∫ t in 0..x, t ^ 2 := by
  have h : (fun t ↦ (sin (x - t) - t / 4) ^ 2) =
      fun t ↦ sin (x - t) ^ 2 - 1 / 2 * (t * sin (x - t)) + 1 / 16 * t ^ 2 := by
    funext t
    ring
  unfold f
  rw [h, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- ∫_0^x sin²(x - t) dt = x/2 - (sin 2x)/4。 -/
theorem integral_sin_sub_sq (x : ℝ) :
    ∫ t in 0..x, sin (x - t) ^ 2 = x / 2 - sin (2 * x) / 4 := by
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ sin t ^ 2) x, integral_sin_sq,
    sin_two_mul]
  simp
  ring

/-- (2) f(x) = (sin x)/2 - (sin 2x)/4 + x³/48。 -/
theorem part2 (x : ℝ) : f x = sin x / 2 - sin (2 * x) / 4 + x ^ 3 / 48 := by
  rw [f_eq_integrals, integral_sin_sub_sq, part1, integral_pow]
  ring

/-- 2倍角の公式で，x ≠ 0 のとき f(x)/x³ = (1/2)·(sin x/x)·((1 - cos x)/x²) + 1/48。 -/
theorem f_div_cube {x : ℝ} (hx : x ≠ 0) :
    f x / x ^ 3 = 1 / 2 * (sin x / x) * ((1 - cos x) / x ^ 2) + 1 / 48 := by
  rw [part2, sin_two_mul]
  field_simp
  ring

/-- x → 0 のとき (1 - cos x)/x² → 1/2（1 - cos x = 2sin²(x/2) による）。 -/
theorem tendsto_one_sub_cos_div_sq :
    Tendsto (fun x ↦ (1 - cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hhalf : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ ↦ x / 2) (𝓝 0) (𝓝 (0 / 2)) :=
        (continuous_id.div_const 2).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_ne_zero hx two_ne_zero
  have h := (tendsto_sin_div_nhdsNE_zero.comp hhalf).pow 2 |>.const_mul (1 / 2)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : x ≠ 0 := hx
  have hc : cos x = 1 - 2 * sin (x / 2) ^ 2 := by
    have h2 : cos (2 * (x / 2)) = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := cos_two_mul' _
    rw [show 2 * (x / 2) = x by ring, cos_sq'] at h2
    linarith
  simp only [Function.comp_apply]
  rw [hc]
  field_simp
  ring

/-- (3) x → 0 のとき f(x)/x³ → 13/48。 -/
theorem part3 : Tendsto (fun x ↦ f x / x ^ 3) (𝓝[≠] 0) (𝓝 (13 / 48)) := by
  have h := ((tendsto_sin_div_nhdsNE_zero.const_mul (1 / 2)).mul
    tendsto_one_sub_cos_div_sq).add_const (1 / 48)
  rw [show (1 / 2 * 1 * (1 / 2) + 1 / 48 : ℝ) = 13 / 48 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (f_div_cube hx).symm

namespace Alt.Substitution

/-- u = x - t と置くと ∫_0^x t sin(x - t) dt = ∫_0^x (x - u) sin u du。 -/
theorem integral_eq_sub_mul_sin (x : ℝ) :
    ∫ t in 0..x, t * sin (x - t) = ∫ u in 0..x, (x - u) * sin u := by
  have h : (fun t ↦ t * sin (x - t)) = fun t ↦ (fun u ↦ (x - u) * sin u) (x - t) := by
    funext t
    simp
  rw [h, intervalIntegral.integral_comp_sub_left (fun u ↦ (x - u) * sin u) x]
  simp

/-- 部分積分で ∫_0^x u sin u du = sin x - x cos x。 -/
theorem integral_mul_sin (x : ℝ) : ∫ u in 0..x, u * sin u = sin x - x * cos x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun u ↦ u) (u' := fun _ ↦ 1)
    (v := fun u ↦ -cos u) (v' := fun u ↦ sin u)
    (fun u _ ↦ hasDerivAt_id u) (fun u _ ↦ (hasDerivAt_cos u).neg.congr_deriv (neg_neg _))
    intervalIntegrable_const (continuous_sin.intervalIntegrable _ _)]
  simp only [one_mul, intervalIntegral.integral_neg, integral_cos, sin_zero]
  ring

/-- (1) 別解（置換積分）：u = x - t と置き，∫_0^x t sin(x - t) dt = x - sin x。 -/
theorem part1 (x : ℝ) : ∫ t in 0..x, t * sin (x - t) = x - sin x := by
  have h : (fun u ↦ (x - u) * sin u) = fun u ↦ x * sin u - u * sin u := by
    funext u
    ring
  rw [integral_eq_sub_mul_sin, h, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_sin, integral_mul_sin, cos_zero]
  · ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- u = x - t と置くと f(x) = ∫_0^x {sin u - (x - u)/4}² du。 -/
theorem f_eq_integral_sub (x : ℝ) : f x = ∫ u in 0..x, (sin u - (x - u) / 4) ^ 2 := by
  have h : (fun t ↦ (sin (x - t) - t / 4) ^ 2) =
      fun t ↦ (fun u ↦ (sin u - (x - u) / 4) ^ 2) (x - t) := by
    funext t
    simp
  unfold f
  rw [h, intervalIntegral.integral_comp_sub_left (fun u ↦ (sin u - (x - u) / 4) ^ 2) x]
  simp

/-- ∫_0^x (x - u)² du = x³/3。 -/
theorem integral_sub_sq (x : ℝ) : ∫ u in 0..x, (x - u) ^ 2 = x ^ 3 / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ 2) x, integral_pow]
  norm_num

/-- 展開して f(x) = ∫ sin²u du - (x/2)∫ sin u du + (1/2)∫ u sin u du + (1/16)∫ (x - u)² du
（積分はすべて 0 から x まで）。 -/
theorem f_eq_integrals (x : ℝ) :
    f x = (∫ u in 0..x, sin u ^ 2) - x / 2 * (∫ u in 0..x, sin u) +
      1 / 2 * (∫ u in 0..x, u * sin u) + 1 / 16 * ∫ u in 0..x, (x - u) ^ 2 := by
  have h : (fun u ↦ (sin u - (x - u) / 4) ^ 2) =
      fun u ↦ sin u ^ 2 - x / 2 * sin u + 1 / 2 * (u * sin u) + 1 / 16 * (x - u) ^ 2 := by
    funext u
    ring
  rw [f_eq_integral_sub, h, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- (2) 別解（置換積分）：u = x - t と置いて展開し，
f(x) = (sin x)/2 - (sin 2x)/4 + x³/48。 -/
theorem part2 (x : ℝ) : f x = sin x / 2 - sin (2 * x) / 4 + x ^ 3 / 48 := by
  rw [f_eq_integrals, integral_sin_sq, integral_sin, integral_mul_sin, integral_sub_sq,
    sin_two_mul]
  simp only [sin_zero, cos_zero]
  ring

end Alt.Substitution

namespace Alt.Taylor

/-- |x| ≦ 1/2 のとき，sin の3次までの展開の誤差評価から |f(x)/x³ - 13/48| ≦ x²/10。 -/
theorem abs_f_div_cube_sub_le {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2) :
    |f x / x ^ 3 - 13 / 48| ≤ x ^ 2 / 10 := by
  have h1 := sin_bound (x := x) (by linarith)
  have h2 := sin_bound (x := 2 * x) (by rw [abs_mul, abs_two]; linarith)
  rw [show |2 * x| ^ 5 = 32 * |x| ^ 5 by rw [abs_mul, abs_two]; ring] at h2
  have heq : f x / x ^ 3 - 13 / 48 =
      ((sin x - (x - x ^ 3 / 6)) / 2 - (sin (2 * x) - (2 * x - (2 * x) ^ 3 / 6)) / 4) / x ^ 3 := by
    rw [part2]
    field_simp
    ring
  have hpos : 0 < |x| := abs_pos.2 hx0
  rw [heq, abs_div, div_le_iff₀ (by positivity), abs_pow, ← sq_abs x]
  have htri : |(sin x - (x - x ^ 3 / 6)) / 2 - (sin (2 * x) - (2 * x - (2 * x) ^ 3 / 6)) / 4| ≤
      |sin x - (x - x ^ 3 / 6)| / 2 + |sin (2 * x) - (2 * x - (2 * x) ^ 3 / 6)| / 4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_two, show |(4 : ℝ)| = 4 by norm_num]
  rw [show |x| ^ 2 / 10 * |x| ^ 3 = |x| ^ 5 / 10 by ring]
  have h5 : 0 ≤ |x| ^ 5 := by positivity
  linarith

/-- (3) 別解（テイラー展開）：sin x = x - x³/6 + O(x⁵) から f(x)/x³ = 13/48 + O(x²) として，
x → 0 のとき f(x)/x³ → 13/48。 -/
theorem part3 : Tendsto (fun x ↦ f x / x ^ 3) (𝓝[≠] 0) (𝓝 (13 / 48)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun x : ℝ ↦ x ^ 2 / 10) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ ↦ x ^ 2 / 10) (𝓝 0) (𝓝 (0 ^ 2 / 10)) :=
      ((continuous_pow 2).div_const 10).tendsto 0
    rw [show (0 : ℝ) ^ 2 / 10 = 0 by norm_num] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  have hball : ∀ᶠ x in 𝓝[≠] (0 : ℝ), |x| ≤ 1 / 2 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    simpa using hx
  filter_upwards [self_mem_nhdsWithin, hball] with x hx0 hx
  exact abs_f_div_cube_sub_le hx0 hx

end Alt.Taylor

namespace Alt.Rescaling

/-- x ≠ 0 のとき sin(x(1 - s)) = x·(1 - s)·sinc(x(1 - s))（s = 1 でも両辺 0）。 -/
theorem sin_mul_one_sub_eq {x : ℝ} (hx : x ≠ 0) (s : ℝ) :
    sin (x * (1 - s)) = x * ((1 - s) * sinc (x * (1 - s))) := by
  by_cases hs : 1 - s = 0
  · simp [hs]
  · rw [sinc_of_ne_zero (mul_ne_zero hx hs)]
    field_simp

/-- t = xs と置くと，x ≠ 0 のとき f(x)/x³ = ∫_0^1 {(1 - s)·sinc(x(1 - s)) - s/4}² ds
（sinc(x(1 - s))·(1 - s) = sin(x(1 - s))/x）。 -/
theorem f_div_cube_eq_integral {x : ℝ} (hx : x ≠ 0) :
    f x / x ^ 3 = ∫ s in 0..1, ((1 - s) * sinc (x * (1 - s)) - s / 4) ^ 2 := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun t ↦ (sin (x - t) - t / 4) ^ 2) hx (a := 0) (b := 1)
  rw [mul_zero, mul_one] at hsub
  have hg : (fun s ↦ (sin (x - x * s) - x * s / 4) ^ 2) =
      fun s ↦ x ^ 2 * ((1 - s) * sinc (x * (1 - s)) - s / 4) ^ 2 := by
    funext s
    rw [show x - x * s = x * (1 - s) by ring, sin_mul_one_sub_eq hx]
    ring
  rw [hg, intervalIntegral.integral_const_mul, smul_eq_mul] at hsub
  unfold f
  rw [div_eq_iff (pow_ne_zero 3 hx)]
  have : ∫ t in 0..x, (sin (x - t) - t / 4) ^ 2 =
      x * (x⁻¹ * ∫ t in 0..x, (sin (x - t) - t / 4) ^ 2) :=
    (mul_inv_cancel_left₀ hx _).symm
  rw [this, ← hsub]
  ring

/-- ∫_0^1 {(1 - s)·sinc(x(1 - s)) - s/4}² ds は x について連続。 -/
theorem continuous_integral :
    Continuous fun x ↦ ∫ s in 0..1, ((1 - s) * sinc (x * (1 - s)) - s / 4) ^ 2 := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((continuous_const.sub continuous_snd).mul
    (continuous_sinc.comp (continuous_fst.mul (continuous_const.sub continuous_snd))) |>.sub
    (continuous_snd.div_const 4)).pow 2

/-- x = 0 での値は ∫_0^1 (1 - 5s/4)² ds = 13/48。 -/
theorem integral_at_zero :
    ∫ s in 0..1, ((1 - s) * sinc (0 * (1 - s)) - s / 4) ^ 2 = 13 / 48 := by
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ -(4 / 15) * (1 - 5 / 4 * s) ^ 3)
        (((1 - s) * sinc (0 * (1 - s)) - s / 4) ^ 2) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 5 / 4 * s) (-(5 / 4)) s := by
      simpa using ((hasDerivAt_id s).const_mul (5 / 4)).const_sub 1
    convert (h1.pow 3).const_mul (-(4 / 15)) using 1
    simp only [zero_mul, sinc_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by
      fun_prop) _ _)]
  norm_num

/-- (3) 別解（積分変数の尺度変換）：t = xs と置き，f(x)/x³ を区間 [0, 1] 上の積分で表して，
積分と極限を交換する。 -/
theorem part3 : Tendsto (fun x ↦ f x / x ^ 3) (𝓝[≠] 0) (𝓝 (13 / 48)) := by
  have h := (continuous_integral.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [integral_at_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (f_div_cube_eq_integral hx).symm

end Alt.Rescaling

end NyushiMath.Hokkaido.Y2026.Science.Problem02
