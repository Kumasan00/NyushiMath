module

public import Mathlib

/-!
# 九州大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Science.Problem02

open Real

/-- (1) y = tan x のとき，dy/dx = 1 + y²（tan x が定義される cos x ≠ 0 の点で）。 -/
theorem part1 (x y : ℝ) (hx : cos x ≠ 0) (hy : y = tan x) : HasDerivAt tan (1 + y ^ 2) x := by
  have h := hasDerivAt_tan hx
  rwa [one_div, ← inv_one_add_tan_sq hx, inv_inv, ← hy] at h

/-- 0 ≤ x ≤ π/4 ならば cos x ≠ 0。 -/
theorem cos_ne_zero_of_mem {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 4)) : cos x ≠ 0 :=
  (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩).ne'

/-- 0 ≤ x ≤ π/4 ならば 0 ≤ tan x ≤ 1。 -/
theorem tan_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 4)) : tan x ∈ Set.Icc 0 1 := by
  refine ⟨tan_nonneg_of_nonneg_of_le_pi_div_two hx.1 (by linarith [hx.2, pi_pos]), ?_⟩
  rw [← tan_pi_div_four]
  exact strictMonoOn_tan.monotoneOn ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hx.2

/-- 被積分関数は，t = tan x として (t² - 2)/(t² - 4) · (1 + t²) と書ける（t² ≠ 4 のとき）。 -/
theorem integrand_eq {t : ℝ} (ht : t ^ 2 - 4 ≠ 0) :
    (t ^ 4 - t ^ 2 - 2) / (t ^ 2 - 4) = (t ^ 2 - 2) / (t ^ 2 - 4) * (1 + t ^ 2) := by
  field_simp
  ring

/-- 0 ≤ t ≤ 1 ならば t² - 4 ≠ 0。 -/
theorem sq_sub_four_ne_zero {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : t ^ 2 - 4 ≠ 0 := by
  nlinarith [ht.1, ht.2]

/-- t = tan x と置換すると，dt = (1 + t²) dx より
∫₀^{π/4} (tan⁴x - tan²x - 2)/(tan²x - 4) dx = ∫₀¹ (t² - 2)/(t² - 4) dt。 -/
theorem integral_eq_integral_rational :
    ∫ x in (0 : ℝ)..π / 4, (tan x ^ 4 - tan x ^ 2 - 2) / (tan x ^ 2 - 4) =
      ∫ t in (0 : ℝ)..1, (t ^ 2 - 2) / (t ^ 2 - 4) := by
  have hI : Set.uIcc 0 (π / 4) = Set.Icc 0 (π / 4) := Set.uIcc_of_le (by linarith [pi_pos])
  have hcongr : Set.EqOn (fun x ↦ (tan x ^ 4 - tan x ^ 2 - 2) / (tan x ^ 2 - 4))
      (fun x ↦ ((fun t ↦ (t ^ 2 - 2) / (t ^ 2 - 4)) ∘ tan) x * (1 + tan x ^ 2))
      (Set.uIcc 0 (π / 4)) := by
    intro x hx
    rw [hI] at hx
    exact integrand_eq (sq_sub_four_ne_zero (tan_mem_Icc hx))
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_mul_deriv'
    (f := tan) (f' := fun x ↦ 1 + tan x ^ 2), tan_zero, tan_pi_div_four]
  · intro x hx
    rw [hI] at hx
    exact part1 x (tan x) (cos_ne_zero_of_mem hx) rfl
  · rw [hI]
    exact (continuousOn_tan.mono fun x hx ↦ cos_ne_zero_of_mem hx).pow 2 |>.const_add 1
  · rw [hI]
    rintro _ ⟨x, hx, rfl⟩
    have := tan_mem_Icc hx
    exact ((continuousAt_id.pow 2).sub continuousAt_const |>.div
      ((continuousAt_id.pow 2).sub continuousAt_const)
      (sq_sub_four_ne_zero this)).continuousWithinAt

/-- (t² - 2)/(t² - 4) = 1 + (1/2)/(t - 2) - (1/2)/(t + 2)（部分分数分解，t ≠ ±2）。 -/
theorem rational_eq {t : ℝ} (h₁ : t - 2 ≠ 0) (h₂ : t + 2 ≠ 0) :
    (t ^ 2 - 2) / (t ^ 2 - 4) = 1 + 1 / 2 * (t - 2)⁻¹ - 1 / 2 * (t + 2)⁻¹ := by
  have h : t ^ 2 - 4 ≠ 0 := by
    rw [show t ^ 2 - 4 = (t - 2) * (t + 2) by ring]
    exact mul_ne_zero h₁ h₂
  field_simp
  ring

/-- ∫₀¹ (t² - 2)/(t² - 4) dt = 1 - (1/2) log 3。 -/
theorem integral_rational :
    ∫ t in (0 : ℝ)..1, (t ^ 2 - 2) / (t ^ 2 - 4) = 1 - 1 / 2 * Real.log 3 := by
  have hI : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have h₁ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t - 2 ≠ 0 := by
    intro t ht; rw [hI] at ht; linarith [ht.2]
  have h₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, t + 2 ≠ 0 := by
    intro t ht; rw [hI] at ht; linarith [ht.1]
  have i₁ : IntervalIntegrable (fun t : ℝ ↦ (t - 2)⁻¹) MeasureTheory.volume 0 1 :=
    (ContinuousOn.inv₀ (by fun_prop) h₁).intervalIntegrable
  have i₂ : IntervalIntegrable (fun t : ℝ ↦ (t + 2)⁻¹) MeasureTheory.volume 0 1 :=
    (ContinuousOn.inv₀ (by fun_prop) h₂).intervalIntegrable
  rw [intervalIntegral.integral_congr (fun t ht ↦ rational_eq (h₁ t ht) (h₂ t ht)),
    intervalIntegral.integral_sub ((intervalIntegrable_const).add (i₁.const_mul _))
      (i₂.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (i₁.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun t ↦ t⁻¹),
    intervalIntegral.integral_comp_add_right (fun t ↦ t⁻¹),
    integral_inv (by rw [Set.uIcc_of_le (by norm_num)]; simp),
    integral_inv (by rw [Set.uIcc_of_le (by norm_num)]; simp)]
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  ring

/-- (2) ∫₀^{π/4} (tan⁴x - tan²x - 2)/(tan²x - 4) dx = 1 - (1/2) log 3。 -/
theorem part2 :
    ∫ x in (0 : ℝ)..π / 4, (tan x ^ 4 - tan x ^ 2 - 2) / (tan x ^ 2 - 4) =
      1 - 1 / 2 * Real.log 3 := by
  rw [integral_eq_integral_rational, integral_rational]

namespace Alt.Antiderivative

/-- 0 ≤ x ≤ π/4 で，F(x) = tan x + (1/2) log (2 - tan x) - (1/2) log (2 + tan x) を微分すると
被積分関数 (tan⁴x - tan²x - 2)/(tan²x - 4) になる。 -/
theorem hasDerivAt_antiderivative {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 4)) :
    HasDerivAt (fun x ↦ tan x + 1 / 2 * Real.log (2 - tan x) - 1 / 2 * Real.log (2 + tan x))
      ((tan x ^ 4 - tan x ^ 2 - 2) / (tan x ^ 2 - 4)) x := by
  have ht := tan_mem_Icc hx
  have h₁ : 2 - tan x ≠ 0 := by linarith [ht.2]
  have h₂ : 2 + tan x ≠ 0 := by linarith [ht.1]
  have h₃ : tan x ^ 2 - 4 ≠ 0 := by nlinarith [ht.1, ht.2]
  have hd := part1 x (tan x) (cos_ne_zero_of_mem hx) rfl
  have := (hd.add (((hasDerivAt_const x (2 : ℝ)).sub hd).log h₁ |>.const_mul (1 / 2))).sub
    (((hasDerivAt_const x (2 : ℝ)).add hd).log h₂ |>.const_mul (1 / 2))
  convert this using 1
  simp only [Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

/-- (2) 別解（原始関数）：∫₀^{π/4} (tan⁴x - tan²x - 2)/(tan²x - 4) dx = 1 - (1/2) log 3。 -/
theorem part2 :
    ∫ x in (0 : ℝ)..π / 4, (tan x ^ 4 - tan x ^ 2 - 2) / (tan x ^ 2 - 4) =
      1 - 1 / 2 * Real.log 3 := by
  have hI : Set.uIcc 0 (π / 4) = Set.Icc 0 (π / 4) := Set.uIcc_of_le (by linarith [pi_pos])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_antiderivative (hI ▸ hx))]
  · rw [tan_zero, tan_pi_div_four]
    norm_num
  · refine ContinuousOn.intervalIntegrable ?_
    rw [hI]
    have htan : ContinuousOn tan (Set.Icc 0 (π / 4)) :=
      continuousOn_tan.mono fun x hx ↦ cos_ne_zero_of_mem hx
    exact ((htan.pow 4).sub (htan.pow 2) |>.sub continuousOn_const).div
      ((htan.pow 2).sub continuousOn_const) fun x hx ↦ by
        have ht := tan_mem_Icc hx
        nlinarith [ht.1, ht.2]

end Alt.Antiderivative

end NyushiMath.Kyushu.Y2025.Science.Problem02
