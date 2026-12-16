module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem01

open Real

/-- 問1 の z が動く範囲：絶対値が 2 である複素数全体。 -/
def D : Set ℂ := {z | ‖z‖ = 2}

/-- 問1 で最大値・最小値を求める量 |z - i/z|。 -/
noncomputable def f (z : ℂ) : ℝ := ‖z - Complex.I / z‖

/-- |z| = 2 のとき，|z - i/z| = |z² - i|/2。 -/
theorem f_eq {z : ℂ} (hz : z ∈ D) : f z = ‖z ^ 2 - Complex.I‖ / 2 := by
  have hz' : ‖z‖ = 2 := hz
  have h0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz'
  have : z - Complex.I / z = (z ^ 2 - Complex.I) / z := by
    field_simp
  rw [f, this, norm_div, hz']

/-- |w| = 4 のとき，|w - i|² = 17 - 2 Im w。 -/
theorem norm_sub_I_sq {w : ℂ} (hw : ‖w‖ = 4) : ‖w - Complex.I‖ ^ 2 = 17 - 2 * w.im := by
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  nlinarith

/-- |z| = 2 のとき，|z - i/z|² = (17 - 2 Im z²)/4。 -/
theorem f_sq {z : ℂ} (hz : z ∈ D) : f z ^ 2 = (17 - 2 * (z ^ 2).im) / 4 := by
  have hz' : ‖z‖ = 2 := hz
  have h4 : ‖z ^ 2‖ = 4 := by rw [norm_pow, hz']; norm_num
  rw [f_eq hz, div_pow, norm_sub_I_sq h4]
  norm_num

/-- |z| = 2 のとき，3/2 ≤ |z - i/z| ≤ 5/2。 -/
theorem f_mem_Icc {z : ℂ} (hz : z ∈ D) : f z ∈ Set.Icc (3 / 2) (5 / 2) := by
  have hz' : ‖z‖ = 2 := hz
  have h4 : ‖z ^ 2‖ = 4 := by rw [norm_pow, hz']; norm_num
  have him := abs_le.1 ((Complex.abs_im_le_norm (z ^ 2)).trans h4.le)
  have hsq := f_sq hz
  have hnn : 0 ≤ f z := norm_nonneg _
  constructor <;> nlinarith

/-- z = √2 + √2 i は |z| = 2 を満たし，|z - i/z| = 3/2。 -/
theorem f_min : (⟨√2, √2⟩ : ℂ) ∈ D ∧ f ⟨√2, √2⟩ = 3 / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hD : (⟨√2, √2⟩ : ℂ) ∈ D := by
    change ‖(⟨√2, √2⟩ : ℂ)‖ = 2
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_mk, h2]
    norm_num
  refine ⟨hD, ?_⟩
  have hsq := f_sq hD
  have him : ((⟨√2, √2⟩ : ℂ) ^ 2).im = 4 := by
    simp [pow_two, h2]; norm_num
  rw [him] at hsq
  have hnn : 0 ≤ f ⟨√2, √2⟩ := norm_nonneg _
  nlinarith

/-- z = √2 - √2 i は |z| = 2 を満たし，|z - i/z| = 5/2。 -/
theorem f_max : (⟨√2, -√2⟩ : ℂ) ∈ D ∧ f ⟨√2, -√2⟩ = 5 / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hD : (⟨√2, -√2⟩ : ℂ) ∈ D := by
    change ‖(⟨√2, -√2⟩ : ℂ)‖ = 2
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  refine ⟨hD, ?_⟩
  have hsq := f_sq hD
  have him : ((⟨√2, -√2⟩ : ℂ) ^ 2).im = -4 := by
    simp [pow_two, h2]; norm_num
  rw [him] at hsq
  have hnn : 0 ≤ f ⟨√2, -√2⟩ := norm_nonneg _
  nlinarith

/-- 問1 |z| = 2 のとき，|z - i/z| の最大値は 5/2，最小値は 3/2。 -/
theorem part1 : IsGreatest (f '' D) (5 / 2) ∧ IsLeast (f '' D) (3 / 2) := by
  refine ⟨⟨⟨_, f_max.1, f_max.2⟩, ?_⟩, ⟨⟨_, f_min.1, f_min.2⟩, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (f_mem_Icc hz).2
  · rintro _ ⟨z, hz, rfl⟩
    exact (f_mem_Icc hz).1

/-- 被積分関数の分解：(x√(x² + 1) + 2x³ + 1)/(x² + 1)
= x/√(x² + 1) + 2x - 2x/(x² + 1) + 1/(1 + x²)。 -/
theorem integrand_eq (x : ℝ) :
    (x * √(x ^ 2 + 1) + 2 * x ^ 3 + 1) / (x ^ 2 + 1) =
      x / √(x ^ 2 + 1) + 2 * x - 2 * x / (x ^ 2 + 1) + 1 / (1 + x ^ 2) := by
  have hp : 0 < x ^ 2 + 1 := by positivity
  have hs : 0 < √(x ^ 2 + 1) := Real.sqrt_pos.2 hp
  have hss : √(x ^ 2 + 1) * √(x ^ 2 + 1) = x ^ 2 + 1 := Real.mul_self_sqrt hp.le
  rw [add_comm 1 (x ^ 2)]
  field_simp
  linear_combination x * hss

/-- √(x² + 1) + x² - log(x² + 1) の導関数は x/√(x² + 1) + 2x - 2x/(x² + 1)。 -/
theorem hasDerivAt_sqrt_add_sq_sub_log (x : ℝ) :
    HasDerivAt (fun x ↦ √(x ^ 2 + 1) + x ^ 2 - Real.log (x ^ 2 + 1))
      (x / √(x ^ 2 + 1) + 2 * x - 2 * x / (x ^ 2 + 1)) x := by
  have hp : 0 < x ^ 2 + 1 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  have h4 := ((h1.sqrt hp.ne').add (hasDerivAt_pow 2 x)).sub (h1.log hp.ne')
  convert h4 using 1
  have hs : √(x ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp
  ring

/-- ∫₀^√3 (x/√(x² + 1) + 2x - 2x/(x² + 1)) dx = [√(x² + 1) + x² - log(x² + 1)]₀^√3
= 4 - 2 log 2。 -/
theorem integral_sqrt_add_sq_sub_log :
    ∫ x in (0 : ℝ)..√3, (x / √(x ^ 2 + 1) + 2 * x - 2 * x / (x ^ 2 + 1)) =
      4 - 2 * Real.log 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_sqrt_add_sq_sub_log x)]
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hl : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    simp only [h3]
    norm_num [h4, hl]
    ring
  · apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, √(x ^ 2 + 1) ≠ 0 := fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne'
    have : ∀ x : ℝ, x ^ 2 + 1 ≠ 0 := fun x ↦ by positivity
    fun_prop (disch := assumption)

/-- 0 ≤ θ ≤ π/3 のとき cos θ > 0。 -/
theorem cos_pos_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 3)) : 0 < cos θ :=
  cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩

/-- x = tan θ（0 ≤ θ ≤ π/3）と置換すると，dx = dθ/cos² θ，1/(1 + tan² θ) = cos² θ より
∫₀^√3 1/(1 + x²) dx = ∫₀^{π/3} dθ = π/3。 -/
theorem integral_one_div_one_add_sq_eq :
    ∫ x in (0 : ℝ)..√3, 1 / (1 + x ^ 2) = π / 3 := by
  have hle : (0 : ℝ) ≤ π / 3 := by positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 3) (f := tan)
    (f' := fun θ ↦ 1 / cos θ ^ 2) (g := fun x ↦ 1 / (1 + x ^ 2))
    (fun θ hθ ↦ hasDerivAt_tan (cos_pos_of_mem_Icc (by rwa [Set.uIcc_of_le hle] at hθ)).ne')
    (by
      rw [Set.uIcc_of_le hle]
      intro θ hθ
      exact (continuousAt_const.div (continuous_cos.continuousAt.pow 2)
        (pow_ne_zero 2 (cos_pos_of_mem_Icc hθ).ne')).continuousWithinAt)
    (by
      have : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x ↦ by positivity
      fun_prop (disch := assumption))
  rw [tan_zero, tan_pi_div_three] at hsub
  rw [← hsub, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
  · simp
  · intro θ hθ
    have hc := (cos_pos_of_mem_Icc (by rwa [Set.uIcc_of_le hle] at hθ)).ne'
    simp only [Function.comp_apply]
    rw [one_div (1 + tan θ ^ 2), inv_one_add_tan_sq hc]
    field_simp

/-- 問2 (1) ∫₀^√3 (x√(x² + 1) + 2x³ + 1)/(x² + 1) dx = 4 - 2 log 2 + π/3。 -/
theorem part2_1 :
    ∫ x in (0 : ℝ)..√3, (x * √(x ^ 2 + 1) + 2 * x ^ 3 + 1) / (x ^ 2 + 1) =
      4 - 2 * Real.log 2 + π / 3 := by
  simp_rw [integrand_eq]
  have h1 : IntervalIntegrable
      (fun x : ℝ ↦ x / √(x ^ 2 + 1) + 2 * x - 2 * x / (x ^ 2 + 1)) MeasureTheory.volume 0 √3 := by
    apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, √(x ^ 2 + 1) ≠ 0 := fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne'
    have : ∀ x : ℝ, x ^ 2 + 1 ≠ 0 := fun x ↦ by positivity
    fun_prop (disch := assumption)
  have h2 : IntervalIntegrable (fun x : ℝ ↦ 1 / (1 + x ^ 2)) MeasureTheory.volume 0 √3 := by
    apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x ↦ by positivity
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_add h1 h2, integral_sqrt_add_sq_sub_log,
    integral_one_div_one_add_sq_eq]

/-- 0 ≤ x ≤ π/2 のとき，0 ≤ x/2 ≤ π/4 なので cos(x/2) > 0。 -/
theorem cos_half_pos {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) : 0 < cos (x / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩

/-- 0 ≤ x ≤ π/2 のとき，√((1 - cos x)/(1 + cos x)) = sin(x/2)/cos(x/2)。 -/
theorem sqrt_eq_tan_half {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) :
    √((1 - cos x) / (1 + cos x)) = sin (x / 2) / cos (x / 2) := by
  have hc := cos_half_pos hx
  have hs : 0 ≤ sin (x / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
  have hx2 : x = 2 * (x / 2) := by ring
  have h1 : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
    rw [hx2, cos_two_mul, ← hx2]; nlinarith [sin_sq_add_cos_sq (x / 2)]
  have h2 : 1 + cos x = 2 * cos (x / 2) ^ 2 := by
    rw [hx2, cos_two_mul, ← hx2]; ring
  rw [h1, h2, mul_div_mul_left _ _ two_ne_zero, ← div_pow, Real.sqrt_sq (div_nonneg hs hc.le)]

/-- 0 ≤ x ≤ π/2 で，-2 log(cos(x/2)) の導関数は sin(x/2)/cos(x/2)。 -/
theorem hasDerivAt_primitive2 {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) :
    HasDerivAt (fun x ↦ -2 * Real.log (cos (x / 2))) (sin (x / 2) / cos (x / 2)) x := by
  have hc := cos_half_pos hx
  have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have h2 := h1.cos.log hc.ne'
  convert h2.const_mul (-2) using 1
  field_simp

/-- 問2 (2) ∫₀^{π/2} √((1 - cos x)/(1 + cos x)) dx = log 2。 -/
theorem part2_2 :
    ∫ x in (0 : ℝ)..π / 2, √((1 - cos x) / (1 + cos x)) = Real.log 2 := by
  have hle : (0 : ℝ) ≤ π / 2 := by positivity
  rw [intervalIntegral.integral_congr (g := fun x ↦ sin (x / 2) / cos (x / 2))
    (fun x hx ↦ sqrt_eq_tan_half (by rwa [Set.uIcc_of_le hle] at hx))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_primitive2 (by rwa [Set.uIcc_of_le hle] at hx))]
  · rw [show π / 2 / 2 = π / 4 by ring, cos_pi_div_four,
      Real.log_div (by positivity) two_ne_zero,
      Real.log_sqrt (by norm_num)]
    simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    intro x hx
    have hc := cos_half_pos hx
    exact ((continuous_sin.comp (continuous_id.div_const 2)).continuousAt.div
      (continuous_cos.comp (continuous_id.div_const 2)).continuousAt hc.ne').continuousWithinAt

namespace Alt.TriangleInequality

/-- |z| = 2 のとき，|i/z| = 1/2。 -/
theorem norm_I_div {z : ℂ} (hz : z ∈ D) : ‖Complex.I / z‖ = 1 / 2 := by
  have hz' : ‖z‖ = 2 := hz
  rw [norm_div, Complex.norm_I, hz']

/-- |z| = 2 のとき，三角不等式より 3/2 ≤ |z - i/z| ≤ 5/2。 -/
theorem f_mem_Icc {z : ℂ} (hz : z ∈ D) : f z ∈ Set.Icc (3 / 2) (5 / 2) := by
  have hz' : ‖z‖ = 2 := hz
  have hI := norm_I_div hz
  constructor
  · have := norm_sub_norm_le z (Complex.I / z)
    rw [f]
    linarith
  · have := norm_sub_le z (Complex.I / z)
    rw [f]
    linarith

/-- z = √2 + √2 i のとき，i/z = z/4 なので |z - i/z| = (3/4)|z| = 3/2。 -/
theorem f_min : (⟨√2, √2⟩ : ℂ) ∈ D ∧ f ⟨√2, √2⟩ = 3 / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hD : (⟨√2, √2⟩ : ℂ) ∈ D := by
    change ‖(⟨√2, √2⟩ : ℂ)‖ = 2
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_mk, h2]
    norm_num
  refine ⟨hD, ?_⟩
  have hz' : ‖(⟨√2, √2⟩ : ℂ)‖ = 2 := hD
  have h0 : (⟨√2, √2⟩ : ℂ) ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hz'
    norm_num at hz'
  have hI : Complex.I / ⟨√2, √2⟩ = (⟨√2, √2⟩ : ℂ) / 4 := by
    rw [div_eq_div_iff h0 (by norm_num : (4 : ℂ) ≠ 0)]
    apply Complex.ext <;> norm_num [h2]
  rw [f, hI, show (⟨√2, √2⟩ : ℂ) - (⟨√2, √2⟩ : ℂ) / 4 = (3 / 4 : ℝ) • (⟨√2, √2⟩ : ℂ) by
    rw [Complex.real_smul]; push_cast; ring, norm_smul, hz', Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- z = √2 - √2 i のとき，i/z = -z/4 なので |z - i/z| = (5/4)|z| = 5/2。 -/
theorem f_max : (⟨√2, -√2⟩ : ℂ) ∈ D ∧ f ⟨√2, -√2⟩ = 5 / 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hD : (⟨√2, -√2⟩ : ℂ) ∈ D := by
    change ‖(⟨√2, -√2⟩ : ℂ)‖ = 2
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_mk]
    nlinarith
  refine ⟨hD, ?_⟩
  have hz' : ‖(⟨√2, -√2⟩ : ℂ)‖ = 2 := hD
  have h0 : (⟨√2, -√2⟩ : ℂ) ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hz'
    norm_num at hz'
  have hI : Complex.I / ⟨√2, -√2⟩ = -(⟨√2, -√2⟩ : ℂ) / 4 := by
    rw [div_eq_div_iff h0 (by norm_num : (4 : ℂ) ≠ 0)]
    apply Complex.ext <;> norm_num [h2]
  rw [f, hI, show (⟨√2, -√2⟩ : ℂ) - -(⟨√2, -√2⟩ : ℂ) / 4 = (5 / 4 : ℝ) • (⟨√2, -√2⟩ : ℂ) by
    rw [Complex.real_smul]; push_cast; ring, norm_smul, hz', Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- 問1 別解（三角不等式）：|z| = 2 のとき，|z - i/z| の最大値は 5/2，最小値は 3/2。 -/
theorem part1 : IsGreatest (f '' D) (5 / 2) ∧ IsLeast (f '' D) (3 / 2) := by
  refine ⟨⟨⟨_, f_max.1, f_max.2⟩, ?_⟩, ⟨⟨_, f_min.1, f_min.2⟩, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (f_mem_Icc hz).2
  · rintro _ ⟨z, hz, rfl⟩
    exact (f_mem_Icc hz).1

end Alt.TriangleInequality

namespace Alt.Arctan

/-- √(x² + 1) + x² - log(x² + 1) + arctan x の導関数は
x/√(x² + 1) + 2x - 2x/(x² + 1) + 1/(1 + x²)。 -/
theorem hasDerivAt_primitive1 (x : ℝ) :
    HasDerivAt (fun x ↦ √(x ^ 2 + 1) + x ^ 2 - Real.log (x ^ 2 + 1) + arctan x)
      (x / √(x ^ 2 + 1) + 2 * x - 2 * x / (x ^ 2 + 1) + 1 / (1 + x ^ 2)) x := by
  have hp : 0 < x ^ 2 + 1 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const 1
  have h2 := h1.sqrt hp.ne'
  have h3 := h1.log hp.ne'
  have h4 := (h2.add (hasDerivAt_pow 2 x)).sub h3 |>.add (Real.hasDerivAt_arctan x)
  convert h4 using 1
  have hs : √(x ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp
  ring

/-- 問2 (1) 別解（arctan）：∫₀^√3 (x√(x² + 1) + 2x³ + 1)/(x² + 1) dx = 4 - 2 log 2 + π/3。 -/
theorem part2_1 :
    ∫ x in (0 : ℝ)..√3, (x * √(x ^ 2 + 1) + 2 * x ^ 3 + 1) / (x ^ 2 + 1) =
      4 - 2 * Real.log 2 + π / 3 := by
  simp_rw [integrand_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_primitive1 x)]
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hl : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    simp only [h3, Real.arctan_sqrt_three]
    norm_num [h4, hl]
    ring
  · apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, √(x ^ 2 + 1) ≠ 0 := fun x ↦ (Real.sqrt_pos.2 (by positivity)).ne'
    have : ∀ x : ℝ, x ^ 2 + 1 ≠ 0 := fun x ↦ by positivity
    have : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x ↦ by positivity
    fun_prop (disch := assumption)

end Alt.Arctan

namespace Alt.Rationalize

/-- 0 ≤ x ≤ π/2 のとき，cos x ≥ 0 より 1 + cos x > 0。 -/
theorem one_add_cos_pos {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) : 0 < 1 + cos x := by
  have := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩
  linarith

/-- 0 ≤ x ≤ π/2 のとき，根号の中の分母・分子に 1 + cos x を掛けると，sin x ≥ 0 より
√((1 - cos x)/(1 + cos x)) = sin x/(1 + cos x)。 -/
theorem sqrt_eq_sin_div {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) :
    √((1 - cos x) / (1 + cos x)) = sin x / (1 + cos x) := by
  have hc := one_add_cos_pos hx
  have hc' := hc.ne'
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  have h : (1 - cos x) / (1 + cos x) = (sin x / (1 + cos x)) ^ 2 := by
    rw [div_pow, sin_sq, div_eq_div_iff hc' (pow_ne_zero 2 hc')]
    ring
  rw [h, Real.sqrt_sq (div_nonneg hs hc.le)]

/-- 0 ≤ x ≤ π/2 で，-log(1 + cos x) の導関数は sin x/(1 + cos x)。 -/
theorem hasDerivAt_primitive2 {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) :
    HasDerivAt (fun x ↦ -Real.log (1 + cos x)) (sin x / (1 + cos x)) x := by
  have hc := one_add_cos_pos hx
  have h := (((hasDerivAt_cos x).const_add 1).log hc.ne').neg
  convert h using 1
  ring

/-- 問2 (2) 別解（有理化）：∫₀^{π/2} √((1 - cos x)/(1 + cos x)) dx = log 2。 -/
theorem part2_2 :
    ∫ x in (0 : ℝ)..π / 2, √((1 - cos x) / (1 + cos x)) = Real.log 2 := by
  have hle : (0 : ℝ) ≤ π / 2 := by positivity
  rw [intervalIntegral.integral_congr (g := fun x ↦ sin x / (1 + cos x))
    (fun x hx ↦ sqrt_eq_sin_div (by rwa [Set.uIcc_of_le hle] at hx))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_primitive2 (by rwa [Set.uIcc_of_le hle] at hx))]
  · rw [cos_pi_div_two, cos_zero, add_zero, Real.log_one]
    norm_num
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    intro x hx
    exact (continuous_sin.continuousAt.div (continuous_const.add continuous_cos).continuousAt
      (one_add_cos_pos hx).ne').continuousWithinAt

end Alt.Rationalize

end NyushiMath.Kyoto.Y2025.Science.Problem01
