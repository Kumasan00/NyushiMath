module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

open Real

namespace NyushiMath.YNU.Y2026.Science.Problem01

/-- 関数 f(x) = eˣ sin x。 -/
noncomputable def f (x : ℝ) : ℝ := exp x * sin x

/-- 関数 g(x) = eˣ cos x。 -/
noncomputable def g (x : ℝ) : ℝ := exp x * cos x

/-- (1) f'(x) = eˣ(sin x + cos x)，g'(x) = eˣ(cos x - sin x)。 -/
theorem part1 (x : ℝ) :
    HasDerivAt f (exp x * (sin x + cos x)) x ∧ HasDerivAt g (exp x * (cos x - sin x)) x := by
  constructor
  · -- (eˣ)' sin x + eˣ (sin x)' = eˣ sin x + eˣ cos x
    have h : HasDerivAt (fun x ↦ exp x * sin x) (exp x * sin x + exp x * cos x) x :=
      (hasDerivAt_exp x).mul (hasDerivAt_sin x)
    rw [show exp x * (sin x + cos x) = exp x * sin x + exp x * cos x by ring]
    exact h
  · -- (eˣ)' cos x + eˣ (cos x)' = eˣ cos x - eˣ sin x
    have h : HasDerivAt (fun x ↦ exp x * cos x) (exp x * cos x + exp x * -sin x) x :=
      (hasDerivAt_exp x).mul (hasDerivAt_cos x)
    rw [show exp x * (cos x - sin x) = exp x * cos x + exp x * -sin x by ring]
    exact h

/-- f'(x) - g'(x) = 2eˣ sin x より，eˣ sin x = {(1/2)eˣ(sin x - cos x)}'。 -/
theorem hasDerivAt_half_exp_mul_sin_sub_cos (x : ℝ) :
    HasDerivAt (fun x ↦ exp x * (sin x - cos x) / 2) (exp x * sin x) x := by
  obtain ⟨hf, hg⟩ := part1 x
  have h := (hf.sub hg).div_const 2
  have e : (fun x ↦ exp x * (sin x - cos x) / 2) = fun x ↦ (f x - g x) / 2 := by
    funext y
    simp only [f, g]
    ring
  rw [e]
  convert h using 1
  ring

/-- ∫₀^π g'(x) dx = [eˣ cos x]₀^π = -e^π - 1。 -/
theorem integral_deriv_g : ∫ x in (0 : ℝ)..π, exp x * (cos x - sin x) = -exp π - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (part1 x).2)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [g]

/-- (2) ∫₀^π x eˣ sin x dx = ((π - 1)e^π - 1)/2。 -/
theorem part2 : ∫ x in (0 : ℝ)..π, x * exp x * sin x = ((π - 1) * exp π - 1) / 2 := by
  -- 部分積分：∫₀^π x {(1/2)eˣ(sin x - cos x)}' dx
  --   = [x · (1/2)eˣ(sin x - cos x)]₀^π - ∫₀^π (1/2)eˣ(sin x - cos x) dx
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
    (u := fun x ↦ x) (u' := fun _ ↦ (1 : ℝ))
    (v := fun x ↦ exp x * (sin x - cos x) / 2) (v' := fun x ↦ exp x * sin x)
    (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hasDerivAt_half_exp_mul_sin_sub_cos x)
    intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop)
  -- -(1/2)eˣ(sin x - cos x) = (1/2)g'(x)
  have hrest : ∫ x in (0 : ℝ)..π, 1 * (exp x * (sin x - cos x) / 2)
      = -(1 / 2) * ∫ x in (0 : ℝ)..π, exp x * (cos x - sin x) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  simp only [mul_assoc] at hparts ⊢
  rw [hparts, hrest, integral_deriv_g]
  simp
  ring

namespace Alt.Complex

/-- x eˣ sin x は x e^{(1+i)x} の虚部。 -/
theorem mul_exp_mul_sin_eq_im (x : ℝ) :
    x * Real.exp x * Real.sin x = ((x : ℂ) * Complex.exp ((1 + Complex.I) * x)).im := by
  rw [show (1 + Complex.I) * (x : ℂ) = (x : ℂ) + (x : ℂ) * Complex.I by ring, Complex.exp_add,
    Complex.exp_mul_I]
  simp [← Complex.ofReal_exp, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  ring

/-- ∫₀^π x eˣ sin x dx = Im ∫₀^π x e^{(1+i)x} dx。 -/
theorem integral_eq_im :
    ∫ x in (0 : ℝ)..π, x * Real.exp x * Real.sin x
      = (∫ x in (0 : ℝ)..π, (x : ℂ) * Complex.exp ((1 + Complex.I) * x)).im := by
  simp_rw [mul_exp_mul_sin_eq_im]
  simpa using (Complex.imCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
    (f := fun x : ℝ ↦ (x : ℂ) * Complex.exp ((1 + Complex.I) * x))
    (by apply Continuous.intervalIntegrable; fun_prop))

/-- 部分積分：c ≠ 0 のとき ∫₀^π x e^{cx} dx = π e^{cπ}/c - (e^{cπ} - 1)/c²。 -/
theorem integral_mul_cexp {c : ℂ} (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..π, (x : ℂ) * Complex.exp (c * x)
      = π * Complex.exp (c * π) / c - (Complex.exp (c * π) - 1) / c ^ 2 := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
    (u := fun x : ℝ ↦ (x : ℂ)) (u' := fun _ ↦ (1 : ℂ))
    (v := fun x : ℝ ↦ Complex.exp (c * x) / c) (v' := fun x ↦ Complex.exp (c * x))
    (fun x _ ↦ (hasDerivAt_id x).ofReal_comp)
    (fun x _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).const_mul c
      have h2 := h1.cexp.div_const c
      rwa [mul_div_assoc, div_self hc, mul_one] at h2)
    intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop)
  rw [hparts]
  simp only [one_mul]
  rw [intervalIntegral.integral_div, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_zero]
  rw [div_div, ← sq, mul_div_assoc]

/-- e^{(1+i)π} = -e^π。 -/
theorem cexp_one_add_I_mul_pi : Complex.exp ((1 + Complex.I) * π) = -Real.exp π := by
  rw [show (1 + Complex.I) * (π : ℂ) = (π : ℂ) + π * Complex.I by ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  simp

/-- 1/(1+i) = (1-i)/2。 -/
theorem inv_one_add_I : (1 + Complex.I)⁻¹ = (1 - Complex.I) / 2 := by
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext <;> simp <;> norm_num

/-- (2) 別解（複素数）：∫₀^π x eˣ sin x dx = ((π - 1)e^π - 1)/2。 -/
theorem part2 : ∫ x in (0 : ℝ)..π, x * exp x * sin x = ((π - 1) * exp π - 1) / 2 := by
  have hc : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hc2 : ((1 + Complex.I : ℂ) ^ 2)⁻¹ = -Complex.I / 2 := by
    rw [← inv_pow, inv_one_add_I]
    apply Complex.ext <;> simp [pow_two] <;> norm_num
  rw [integral_eq_im, integral_mul_cexp hc, cexp_one_add_I_mul_pi]
  simp only [div_eq_mul_inv, inv_one_add_I, hc2]
  simp [Complex.exp_ofReal_re]
  ring

end Alt.Complex

end NyushiMath.YNU.Y2026.Science.Problem01
