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

/-- 問2 (1) ∫₀^√3 (x√(x² + 1) + 2x³ + 1)/(x² + 1) dx = 4 - 2 log 2 + π/3。 -/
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

/-- 0 ≤ x ≤ π/2 のとき，√((1 - cos x)/(1 + cos x)) = sin(x/2)/cos(x/2)。 -/
theorem sqrt_eq_tan_half {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) :
    √((1 - cos x) / (1 + cos x)) = sin (x / 2) / cos (x / 2) := by
  have hc : 0 < cos (x / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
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
  have hc : 0 < cos (x / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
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
    have hc : 0 < cos (x / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
    exact ((continuous_sin.comp (continuous_id.div_const 2)).continuousAt.div
      (continuous_cos.comp (continuous_id.div_const 2)).continuousAt hc.ne').continuousWithinAt

end NyushiMath.Kyoto.Y2025.Science.Problem01
