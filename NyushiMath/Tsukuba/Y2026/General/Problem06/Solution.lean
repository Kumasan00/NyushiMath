module

public import Mathlib

/-!
# 筑波大学 2026年度入試 文理共通 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem06

open Real

/-- 関数 f の条件：導関数 f'(x) および第2次導関数 f''(x) をもち（f，f' が微分可能），
すべての実数 x について f(x) = eˣ cos x - ∫₀ˣ f(t) sin(t - x) dt を満たす。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ∀ x, f x = exp x * cos x - ∫ t in (0 : ℝ)..x, f t * sin (t - x)

/-- 加法定理 sin(t - x) = sin t cos x - cos t sin x より，
∫₀ˣ f(t) sin(t - x) dt = cos x ∫₀ˣ f(t) sin t dt - sin x ∫₀ˣ f(t) cos t dt。 -/
theorem integral_mul_sin_sub {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, f t * sin (t - x) =
      cos x * (∫ t in (0 : ℝ)..x, f t * sin t) - sin x * ∫ t in (0 : ℝ)..x, f t * cos t := by
  have h : (fun t ↦ f t * sin (t - x)) =
      fun t ↦ cos x * (f t * sin t) - sin x * (f t * cos t) := by
    funext t
    rw [sin_sub]
    ring
  rw [h, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t ↦ cos x * (f t * sin t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t ↦ sin x * (f t * cos t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- cos x ∫₀ˣ f(t) sin t dt - sin x ∫₀ˣ f(t) cos t dt を微分すると，
f(x) sin x cos x の項が打ち消し合い，-(sin x ∫₀ˣ f(t) sin t dt + cos x ∫₀ˣ f(t) cos t dt)。 -/
theorem hasDerivAt_cos_mul_sub_sin_mul {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x ↦ cos x * (∫ t in (0 : ℝ)..x, f t * sin t) -
        sin x * ∫ t in (0 : ℝ)..x, f t * cos t)
      (-(sin x * (∫ t in (0 : ℝ)..x, f t * sin t) + cos x * ∫ t in (0 : ℝ)..x, f t * cos t))
      x := by
  have hA : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t * sin t) (f x * sin x) x :=
    ((hf.mul continuous_sin).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hB : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t * cos t) (f x * cos x) x :=
    ((hf.mul continuous_cos).integral_hasStrictDerivAt 0 x).hasDerivAt
  convert ((hasDerivAt_cos x).mul hA).sub ((hasDerivAt_sin x).mul hB) using 1
  ring

/-- sin x ∫₀ˣ f(t) sin t dt + cos x ∫₀ˣ f(t) cos t dt を微分すると，
cos x ∫₀ˣ f(t) sin t dt - sin x ∫₀ˣ f(t) cos t dt + f(x)（f(x)(sin² x + cos² x) = f(x)）。 -/
theorem hasDerivAt_sin_mul_add_cos_mul {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x ↦ sin x * (∫ t in (0 : ℝ)..x, f t * sin t) +
        cos x * ∫ t in (0 : ℝ)..x, f t * cos t)
      (cos x * (∫ t in (0 : ℝ)..x, f t * sin t) - sin x * (∫ t in (0 : ℝ)..x, f t * cos t) +
        f x) x := by
  have hA : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t * sin t) (f x * sin x) x :=
    ((hf.mul continuous_sin).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hB : HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, f t * cos t) (f x * cos x) x :=
    ((hf.mul continuous_cos).integral_hasStrictDerivAt 0 x).hasDerivAt
  convert ((hasDerivAt_sin x).mul hA).add ((hasDerivAt_cos x).mul hB) using 1
  linear_combination -f x * sin_sq_add_cos_sq x

/-- F'(x) = G(x)，G'(x) = -F(x)，F(0) = G(0) = 0 ならば F = 0
（F² + G² の導関数が 0 なので F² + G² は定数 0）。 -/
theorem eq_zero_of_hasDerivAt_neg {F G : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (-F x) x) (hF0 : F 0 = 0) (hG0 : G 0 = 0) (x : ℝ) : F x = 0 := by
  have hE : ∀ y, HasDerivAt (fun y ↦ F y ^ 2 + G y ^ 2) 0 y := fun y ↦ by
    convert ((hF y).pow 2).add ((hG y).pow 2) using 1
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun y ↦ (hE y).differentiableAt)
    (fun y ↦ (hE y).deriv) x 0
  simp only [hF0, hG0] at hc
  nlinarith [sq_nonneg (F x), sq_nonneg (G x)]

/-- f(x) = eˣ(cos x + (1/2) sin x) - x/2 の導関数は (eˣ(3 cos x - sin x) - 1)/2。 -/
theorem hasDerivAt_answer (x : ℝ) :
    HasDerivAt (fun x ↦ exp x * (cos x + 1 / 2 * sin x) - x / 2)
      ((exp x * (3 * cos x - sin x) - 1) / 2) x := by
  convert ((hasDerivAt_exp x).mul ((hasDerivAt_cos x).add
    ((hasDerivAt_sin x).const_mul (1 / 2 : ℝ)))).sub ((hasDerivAt_id x).div_const 2) using 1
  · funext y
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id]
  · simp only [Pi.add_apply]
    ring

/-- (eˣ(3 cos x - sin x) - 1)/2 の導関数は eˣ(cos x - 2 sin x)。 -/
theorem hasDerivAt_deriv_answer (x : ℝ) :
    HasDerivAt (fun x ↦ (exp x * (3 * cos x - sin x) - 1) / 2) (exp x * (cos x - 2 * sin x)) x := by
  convert ((((hasDerivAt_exp x).mul (((hasDerivAt_cos x).const_mul 3).sub
    (hasDerivAt_sin x))).sub_const 1).div_const 2) using 1
  simp only [Pi.sub_apply]
  ring

/-- 条件を満たす関数 f が存在する。 -/
theorem exists_isF : ∃ f, IsF f := by
  set f : ℝ → ℝ := fun x ↦ exp x * (cos x + 1 / 2 * sin x) - x / 2 with hf_def
  have hc : Continuous f := by rw [hf_def]; fun_prop
  have hd : deriv f = fun x ↦ (exp x * (3 * cos x - sin x) - 1) / 2 :=
    funext fun x ↦ (hasDerivAt_answer x).deriv
  refine ⟨f, fun x ↦ (hasDerivAt_answer x).differentiableAt, ?_, fun x ↦ ?_⟩
  · rw [hd]
    exact fun x ↦ (hasDerivAt_deriv_answer x).differentiableAt
  -- F(x) = f(x) - eˣ cos x + ∫₀ˣ f(t) sin(t - x) dt が F'' = -F，F(0) = F'(0) = 0 を満たす
  have key := eq_zero_of_hasDerivAt_neg
    (F := fun x ↦ f x - exp x * cos x + (cos x * (∫ t in (0 : ℝ)..x, f t * sin t) -
      sin x * ∫ t in (0 : ℝ)..x, f t * cos t))
    (G := fun x ↦ (exp x * (3 * cos x - sin x) - 1) / 2 - exp x * (cos x - sin x) -
      (sin x * (∫ t in (0 : ℝ)..x, f t * sin t) + cos x * ∫ t in (0 : ℝ)..x, f t * cos t))
    (fun x ↦ by
      convert ((hasDerivAt_answer x).sub ((hasDerivAt_exp x).mul (hasDerivAt_cos x))).add
        (hasDerivAt_cos_mul_sub_sin_mul hc x) using 1
      ring)
    (fun x ↦ by
      convert ((hasDerivAt_deriv_answer x).sub ((hasDerivAt_exp x).mul
        ((hasDerivAt_cos x).sub (hasDerivAt_sin x)))).sub
        (hasDerivAt_sin_mul_add_cos_mul hc x) using 1
      simp only [hf_def, Pi.sub_apply]
      ring)
    (by simp [hf_def]) (by norm_num) x
  rw [integral_mul_sin_sub hc]
  linarith

/-- 部分積分：∫₀ˣ eᵗ cos t dt = [eᵗ cos t]₀ˣ - ∫₀ˣ eᵗ(-sin t) dt = eˣ cos x - 1 + ∫₀ˣ eᵗ sin t dt。 -/
theorem integral_exp_mul_cos_eq (x : ℝ) :
    ∫ t in (0 : ℝ)..x, exp t * cos t = exp x * cos x - 1 + ∫ t in (0 : ℝ)..x, exp t * sin t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := x)
    (u := cos) (u' := fun t ↦ -sin t) (v := exp) (v' := exp)
    (fun t _ ↦ hasDerivAt_cos t) (fun t _ ↦ hasDerivAt_exp t)
    (continuous_sin.neg.intervalIntegrable _ _) (continuous_exp.intervalIntegrable _ _)
  simp only [neg_mul, intervalIntegral.integral_neg, cos_zero, exp_zero] at h
  simp only [mul_comm (exp _)]
  rw [h]
  ring

/-- 部分積分：∫₀ˣ eᵗ sin t dt = [eᵗ sin t]₀ˣ - ∫₀ˣ eᵗ cos t dt = eˣ sin x - ∫₀ˣ eᵗ cos t dt。 -/
theorem integral_exp_mul_sin_eq (x : ℝ) :
    ∫ t in (0 : ℝ)..x, exp t * sin t = exp x * sin x - ∫ t in (0 : ℝ)..x, exp t * cos t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := x)
    (u := sin) (u' := cos) (v := exp) (v' := exp)
    (fun t _ ↦ hasDerivAt_sin t) (fun t _ ↦ hasDerivAt_exp t)
    (continuous_cos.intervalIntegrable _ _) (continuous_exp.intervalIntegrable _ _)
  simp only [sin_zero, zero_mul, sub_zero] at h
  simp only [mul_comm (exp _)]
  rw [h]

/-- (1) ∫₀ˣ eᵗ cos t dt = (eˣ(sin x + cos x) - 1)/2，∫₀ˣ eᵗ sin t dt = (eˣ(sin x - cos x) + 1)/2。 -/
theorem part1 (x : ℝ) :
    ∫ t in (0 : ℝ)..x, exp t * cos t = (exp x * (sin x + cos x) - 1) / 2 ∧
      ∫ t in (0 : ℝ)..x, exp t * sin t = (exp x * (sin x - cos x) + 1) / 2 := by
  have h₁ := integral_exp_mul_cos_eq x
  have h₂ := integral_exp_mul_sin_eq x
  constructor <;> linarith

/-- 加法定理で展開して，f(x) = eˣ cos x - (cos x ∫₀ˣ f(t) sin t dt - sin x ∫₀ˣ f(t) cos t dt)。 -/
theorem eq_of_isF {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) :
    f x = exp x * cos x - (cos x * (∫ t in (0 : ℝ)..x, f t * sin t) -
      sin x * ∫ t in (0 : ℝ)..x, f t * cos t) := by
  rw [hf.2.2 x, integral_mul_sin_sub hf.1.continuous]

/-- 両辺を微分して，f'(x) = eˣ(cos x - sin x) + sin x ∫₀ˣ f(t) sin t dt + cos x ∫₀ˣ f(t) cos t dt。 -/
theorem hasDerivAt_of_isF {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) :
    HasDerivAt f (exp x * (cos x - sin x) + (sin x * (∫ t in (0 : ℝ)..x, f t * sin t) +
      cos x * ∫ t in (0 : ℝ)..x, f t * cos t)) x := by
  have h := ((hasDerivAt_exp x).mul (hasDerivAt_cos x)).sub
    (hasDerivAt_cos_mul_sub_sin_mul hf.1.continuous x)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (eq_of_isF hf))).congr_deriv ?_
  ring

/-- さらに微分して，
f''(x) = -2eˣ sin x + cos x ∫₀ˣ f(t) sin t dt - sin x ∫₀ˣ f(t) cos t dt + f(x)。 -/
theorem hasDerivAt_deriv_of_isF {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) :
    HasDerivAt (deriv f) (-2 * exp x * sin x + (cos x * (∫ t in (0 : ℝ)..x, f t * sin t) -
      sin x * ∫ t in (0 : ℝ)..x, f t * cos t) + f x) x := by
  have h := ((hasDerivAt_exp x).mul ((hasDerivAt_cos x).sub (hasDerivAt_sin x))).add
    (hasDerivAt_sin_mul_add_cos_mul hf.1.continuous x)
  refine (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ (hasDerivAt_of_isF hf y).deriv)).congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

/-- (2) f(0) = 1，f'(0) = 1，f''(0) = 1。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f) :
    f 0 = 1 ∧ deriv f 0 = 1 ∧ deriv (deriv f) 0 = 1 := by
  have h0 : f 0 = 1 := by
    rw [hf.2.2 0]
    simp
  refine ⟨h0, ?_, ?_⟩
  · rw [(hasDerivAt_of_isF hf 0).deriv]
    simp
  · rw [(hasDerivAt_deriv_of_isF hf 0).deriv, h0]
    simp

/-- (3) f''(x) = eˣ(cos x - 2 sin x)。 -/
theorem part3 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) :
    deriv (deriv f) x = exp x * (cos x - 2 * sin x) := by
  rw [(hasDerivAt_deriv_of_isF hf x).deriv]
  linear_combination eq_of_isF hf x

/-- f'(x) = f'(0) + ∫₀ˣ f''(t) dt に (1)(2)(3) を代入して，f'(x) = (eˣ(3 cos x - sin x) - 1)/2。 -/
theorem deriv_eq_of_isF {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) :
    deriv f x = (exp x * (3 * cos x - sin x) - 1) / 2 := by
  have h3 : deriv (deriv f) = fun t ↦ exp t * cos t - 2 * (exp t * sin t) :=
    funext fun t ↦ by rw [part3 hf t]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun t _ ↦ (hf.2.1 t).hasDerivAt)
    (by rw [h3]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [h3, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t ↦ exp t * cos t).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t ↦ 2 * (exp t * sin t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, (part1 x).1, (part1 x).2, (part2 hf).2.1] at h
  linear_combination -h

/-- (4) f(x) = eˣ(cos x + (1/2) sin x) - x/2。 -/
theorem part4 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) :
    f x = exp x * (cos x + 1 / 2 * sin x) - x / 2 := by
  -- f(x) = f(0) + ∫₀ˣ f'(t) dt に (1)(2) と f'(x) を代入する
  have hd : deriv f = fun t ↦ 3 / 2 * (exp t * cos t) - 1 / 2 * (exp t * sin t) - 1 / 2 :=
    funext fun t ↦ by rw [deriv_eq_of_isF hf t]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun t _ ↦ (hf.1 t).hasDerivAt)
    (by rw [hd]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [hd, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t ↦
      3 / 2 * (exp t * cos t) - 1 / 2 * (exp t * sin t)).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun t ↦ 3 / 2 * (exp t * cos t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t ↦ 1 / 2 * (exp t * sin t)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, (part1 x).1, (part1 x).2, (part2 hf).1] at h
  simp only [sub_zero, smul_eq_mul] at h
  linear_combination -h

namespace Alt.Antiderivative

/-- (eˣ cos x)' + (eˣ sin x)' = 2eˣ cos x より，eˣ(sin x + cos x)/2 を微分すると eˣ cos x。 -/
theorem hasDerivAt_exp_mul_sin_add_cos (x : ℝ) :
    HasDerivAt (fun x ↦ exp x * (sin x + cos x) / 2) (exp x * cos x) x := by
  convert ((hasDerivAt_exp x).mul ((hasDerivAt_sin x).add (hasDerivAt_cos x))).div_const 2
    using 1
  simp only [Pi.add_apply]
  ring

/-- (eˣ sin x)' - (eˣ cos x)' = 2eˣ sin x より，eˣ(sin x - cos x)/2 を微分すると eˣ sin x。 -/
theorem hasDerivAt_exp_mul_sin_sub_cos (x : ℝ) :
    HasDerivAt (fun x ↦ exp x * (sin x - cos x) / 2) (exp x * sin x) x := by
  convert ((hasDerivAt_exp x).mul ((hasDerivAt_sin x).sub (hasDerivAt_cos x))).div_const 2
    using 1
  simp only [Pi.sub_apply]
  ring

/-- (1) 別解（積の微分から原始関数を求める）：∫₀ˣ eᵗ cos t dt = (eˣ(sin x + cos x) - 1)/2，
∫₀ˣ eᵗ sin t dt = (eˣ(sin x - cos x) + 1)/2。 -/
theorem part1 (x : ℝ) :
    ∫ t in (0 : ℝ)..x, exp t * cos t = (exp x * (sin x + cos x) - 1) / 2 ∧
      ∫ t in (0 : ℝ)..x, exp t * sin t = (exp x * (sin x - cos x) + 1) / 2 := by
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_exp_mul_sin_add_cos t)
      ((by fun_prop : Continuous fun t ↦ exp t * cos t).intervalIntegrable _ _)]
    simp only [exp_zero, sin_zero, cos_zero]
    ring
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_exp_mul_sin_sub_cos t)
      ((by fun_prop : Continuous fun t ↦ exp t * sin t).intervalIntegrable _ _)]
    simp only [exp_zero, sin_zero, cos_zero]
    ring

end Alt.Antiderivative

namespace Alt.Complex

/-- e^{(1+i)t} の実部は eᵗ cos t，虚部は eᵗ sin t。 -/
theorem re_im_exp_one_add_I_mul (t : ℝ) :
    (Complex.exp ((1 + Complex.I) * t)).re = exp t * cos t ∧
      (Complex.exp ((1 + Complex.I) * t)).im = exp t * sin t := by
  simp [Complex.exp_re, Complex.exp_im]

/-- ∫₀ˣ e^{(1+i)t} dt = (e^{(1+i)x} - 1)/(1 + i) = (e^{(1+i)x} - 1)(1 - i)/2。 -/
theorem integral_exp_one_add_I_mul (x : ℝ) :
    ∫ t in (0 : ℝ)..x, Complex.exp ((1 + Complex.I) * t) =
      (Complex.exp ((1 + Complex.I) * x) - 1) * (1 - Complex.I) / 2 := by
  have h : (1 + Complex.I) ≠ 0 := by
    intro h
    simpa using congrArg Complex.re h
  rw [integral_exp_mul_complex h, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    div_eq_div_iff h two_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- (1) 別解（複素指数関数）：∫₀ˣ e^{(1+i)t} dt の実部・虚部として
∫₀ˣ eᵗ cos t dt = (eˣ(sin x + cos x) - 1)/2，∫₀ˣ eᵗ sin t dt = (eˣ(sin x - cos x) + 1)/2。 -/
theorem part1 (x : ℝ) :
    ∫ t in (0 : ℝ)..x, exp t * cos t = (exp x * (sin x + cos x) - 1) / 2 ∧
      ∫ t in (0 : ℝ)..x, exp t * sin t = (exp x * (sin x - cos x) + 1) / 2 := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((1 + Complex.I) * t))
      MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hre := intervalIntegral.intervalIntegral_re hi
  have him := intervalIntegral.intervalIntegral_im hi
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, integral_exp_one_add_I_mul,
    fun t ↦ (re_im_exp_one_add_I_mul t).1, fun t ↦ (re_im_exp_one_add_I_mul t).2] at hre him
  constructor
  · rw [hre]
    simp [Complex.exp_re, Complex.exp_im]
    ring
  · rw [him]
    simp [Complex.exp_re, Complex.exp_im]
    ring

end Alt.Complex

end NyushiMath.Tsukuba.Y2026.General.Problem06
