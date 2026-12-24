module

public import Mathlib
import NyushiMath.Lib.Antiderivative
import NyushiMath.Lib.Integral

/-!
# 日本医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.Medicine.Problem04

open Real

/-! ### 問1 偶関数と奇関数 -/

/-- 関数 b(x) = (1/2){a(x) + a(-x)}。 -/
noncomputable def b (a : ℝ → ℝ) (x : ℝ) : ℝ := 1 / 2 * (a x + a (-x))

/-- 関数 c(x) = (1/2){a(x) - a(-x)}。 -/
noncomputable def c (a : ℝ → ℝ) (x : ℝ) : ℝ := 1 / 2 * (a x - a (-x))

/-- 問1 b(x) は x の偶関数，c(x) は x の奇関数である。 -/
theorem part1 (a : ℝ → ℝ) : Function.Even (b a) ∧ Function.Odd (c a) := by
  constructor
  · intro x
    unfold b
    rw [neg_neg]
    ring
  · intro x
    unfold c
    rw [neg_neg]
    ring

/-! ### 問2，問3 積分の等式を満たす関数 -/

/-- 関数 g(x) = eˣ/(1 + eˣ) + sin x/(3 + cos x)。 -/
noncomputable def g (x : ℝ) : ℝ := exp x / (1 + exp x) + sin x / (3 + cos x)

/-- 関数 f の条件：連続で，(i) f(0) = 2，
(ii) すべての実数 x，h に対して f(x + h) + ∫_x^{x+h} g(t)f(t) dt = f(x)。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ f 0 = 2 ∧ ∀ x h, f (x + h) + ∫ t in x..x + h, g t * f t = f x

/-- 1 + eˣ > 0。 -/
theorem one_add_exp_pos (x : ℝ) : 0 < 1 + exp x := by positivity

/-- 3 + cos x > 0。 -/
theorem three_add_cos_pos (x : ℝ) : 0 < 3 + cos x := by linarith [neg_one_le_cos x]

/-- g は連続である。 -/
theorem continuous_g : Continuous g := by
  unfold g
  exact (continuous_exp.div (by fun_prop) fun x ↦ (one_add_exp_pos x).ne').add
    (continuous_sin.div (by fun_prop) fun x ↦ (three_add_cos_pos x).ne')

/-- (3 + cos x)/(1 + eˣ) の導関数は -g(x)(3 + cos x)/(1 + eˣ) である。 -/
theorem hasDerivAt_answer (x : ℝ) :
    HasDerivAt (fun x ↦ (3 + cos x) / (1 + exp x)) (-g x * ((3 + cos x) / (1 + exp x))) x := by
  have h₁ := (one_add_exp_pos x).ne'
  have h₂ := (three_add_cos_pos x).ne'
  convert ((hasDerivAt_cos x).const_add 3).fun_div ((hasDerivAt_exp x).const_add 1) h₁ using 1
  unfold g
  field_simp
  ring

/-- 条件を満たす関数 f が存在する。 -/
theorem exists_isF : ∃ f, IsF f := by
  -- f(x) = (3 + cos x)/(1 + eˣ) は f' = -gf を満たすので，x から x + h まで積分すると (ii) になる。
  have hc : Continuous fun x ↦ (3 + cos x) / (1 + exp x) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_answer x).continuousAt
  refine ⟨fun x ↦ (3 + cos x) / (1 + exp x), hc, by norm_num, fun x h ↦ ?_⟩
  have h' := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := x + h)
    (fun t _ ↦ hasDerivAt_answer t) ((continuous_g.neg.mul hc).intervalIntegrable _ _)
  simp only [neg_mul, intervalIntegral.integral_neg] at h'
  linarith

/-- 問2 (1) f は微分可能で，f'(x) = -g(x)f(x)。 -/
theorem part2_1 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) : HasDerivAt f (-g x * f x) x := by
  obtain ⟨hc, _, h⟩ := hf
  -- (ii) で x + h = y とおくと f(y) = f(x) - ∫_x^y g(t)f(t) dt。
  have hy : f = fun y ↦ f x - ∫ t in x..y, g t * f t := by
    ext y
    have := h x (y - x)
    rw [add_sub_cancel] at this
    linarith
  -- g(t)f(t) は連続なので，∫_x^y g(t)f(t) dt は y で微分できる。
  have hH := ((continuous_g.mul hc).integral_hasStrictDerivAt x x).hasDerivAt.const_sub (f x)
  rw [neg_mul]
  exact hH.congr_of_eventuallyEq (.of_eq hy)

/-- log((1 + eˣ)/(3 + cos x)) は g の原始関数である。 -/
theorem hasDerivAt_log (x : ℝ) :
    HasDerivAt (fun x ↦ log ((1 + exp x) / (3 + cos x))) (g x) x := by
  -- log(1 + eˣ) - log(3 + cos x) を微分する。
  have h : (fun x ↦ log ((1 + exp x) / (3 + cos x))) =
      fun x ↦ log (1 + exp x) - log (3 + cos x) :=
    funext fun x ↦ log_div (one_add_exp_pos x).ne' (three_add_cos_pos x).ne'
  rw [h]
  convert (((hasDerivAt_exp x).const_add 1).log (one_add_exp_pos x).ne').fun_sub
    (((hasDerivAt_cos x).const_add 3).log (three_add_cos_pos x).ne') using 1
  unfold g
  ring

/-- 問2 (2) g の原始関数 G で G(0) = 0 を満たすものは G(x) = log(2(1 + eˣ)/(3 + cos x)) である。 -/
theorem part2_2 (G : ℝ → ℝ) :
    ((∀ x, HasDerivAt G (g x) x) ∧ G 0 = 0) ↔
      ∀ x, G x = log (2 * (1 + exp x) / (3 + cos x)) := by
  have hlog (x : ℝ) : log (2 * (1 + exp x) / (3 + cos x)) =
      log ((1 + exp x) / (3 + cos x)) + log 2 := by
    rw [mul_div_assoc, log_mul two_ne_zero
      (div_pos (one_add_exp_pos x) (three_add_cos_pos x)).ne', add_comm]
  have h₀ : log ((1 + exp 0) / (3 + cos 0)) = -log 2 := by
    rw [exp_zero, cos_zero, ← log_inv]
    norm_num
  -- G(x) = log((1 + eˣ)/(3 + cos x)) + C とおける。
  rw [NyushiMath.hasDerivAt_iff_exists_eq_add_univ hasDerivAt_log]
  simp only [hlog]
  constructor
  · -- G(0) = 0 から C = log 2。
    rintro ⟨⟨C, hC⟩, hG₀⟩ x
    have := hC 0
    rw [hG₀, h₀] at this
    rw [hC x]
    linarith
  · intro h
    exact ⟨⟨log 2, h⟩, by rw [h 0, h₀, neg_add_cancel]⟩

/-- h(x) = e^{G(x)}f(x) は定数 2 である（h'(x) = 0，h(0) = 2）。 -/
theorem exp_mul_eq_two {f G : ℝ → ℝ} (hf : IsF f) (hG : ∀ x, HasDerivAt G (g x) x)
    (hG₀ : G 0 = 0) (x : ℝ) : exp (G x) * f x = 2 := by
  -- h'(x) = e^{G(x)}g(x)f(x) + e^{G(x)}(-g(x)f(x)) = 0。
  have h (x : ℝ) : HasDerivAt (fun x ↦ exp (G x) * f x) 0 x := by
    convert (hG x).exp.fun_mul (part2_1 hf x) using 1
    ring
  have h' := is_const_of_deriv_eq_zero (fun x ↦ (h x).differentiableAt) (fun x ↦ (h x).deriv) x 0
  simpa [hG₀, hf.2.1] using h'

/-- 問2 (3) f(x) = (3 + cos x)/(1 + eˣ)。 -/
theorem part2_3 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) : f x = (3 + cos x) / (1 + exp x) := by
  obtain ⟨hG, hG₀⟩ := (part2_2 fun x ↦ log (2 * (1 + exp x) / (3 + cos x))).2 fun _ ↦ rfl
  have h₁ := one_add_exp_pos x
  have h₂ := three_add_cos_pos x
  -- 2(1 + eˣ)/(3 + cos x) · f(x) = 2。
  have h := exp_mul_eq_two hf hG hG₀ x
  rw [exp_log (by positivity), div_mul_eq_mul_div, div_eq_iff h₂.ne'] at h
  rw [eq_div_iff h₁.ne']
  linarith

/-- f(x) + f(-x) = 3 + cos x（1/(1 + eˣ) + 1/(1 + e⁻ˣ) = 1）。 -/
theorem add_comp_neg {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) : f x + f (-x) = 3 + cos x := by
  have h₁ := (one_add_exp_pos x).ne'
  have h₂ : 1 + (exp x)⁻¹ ≠ 0 := by positivity
  rw [part2_3 hf, part2_3 hf, cos_neg, exp_neg]
  field_simp
  ring

/-- 定積分 ∫_α^β (3 + cos x) dx = 3(β - α) + sin β - sin α。 -/
theorem integral_three_add_cos (α β : ℝ) :
    ∫ x in α..β, (3 + cos x) = 3 * (β - α) + (sin β - sin α) := by
  rw [intervalIntegral.integral_add (by simp) (continuous_cos.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_cos, smul_eq_mul, mul_comm]

/-- 問3 I = ∫_{-π}^{π} f(x) dx = 3π。 -/
theorem part3 {f : ℝ → ℝ} (hf : IsF f) : ∫ x in -π..π, f x = 3 * π := by
  have hc := hf.1
  have hb : Continuous (b f) := by unfold b; fun_prop
  have hc' : Continuous (c f) := by unfold c; fun_prop
  -- f(x) = b(x) + c(x) と偶関数と奇関数の和に分ける。
  have hbc (x : ℝ) : f x = b f x + c f x := by unfold b c; ring
  have hb₂ (x : ℝ) : 2 * b f x = 3 + cos x := by
    rw [← add_comp_neg hf x]
    unfold b
    ring
  calc ∫ x in -π..π, f x
      = (∫ x in -π..π, b f x) + ∫ x in -π..π, c f x := by
        simp only [hbc]
        exact intervalIntegral.integral_add (hb.intervalIntegrable _ _)
          (hc'.intervalIntegrable _ _)
    _ = 2 * ∫ x in (0 : ℝ)..π, b f x := by
        rw [NyushiMath.integral_of_even (part1 f).1 (hb.intervalIntegrable _ _),
          NyushiMath.integral_of_odd (part1 f).2, add_zero]
    _ = ∫ x in (0 : ℝ)..π, (3 + cos x) := by
        rw [← intervalIntegral.integral_const_mul]
        simp only [hb₂]
    _ = 3 * π := by
        rw [integral_three_add_cos, sin_pi, sin_zero]
        ring

namespace Alt.OdeUniqueness

/-- |g(x)| ≤ 2（0 < eˣ/(1 + eˣ) < 1，|sin x/(3 + cos x)| ≤ 1）。 -/
theorem abs_g_le (x : ℝ) : |g x| ≤ 2 := by
  have h₁ := one_add_exp_pos x
  have h₂ := three_add_cos_pos x
  have h₃ : |exp x / (1 + exp x)| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one h₁]
    linarith
  have h₄ : |sin x / (3 + cos x)| ≤ 1 := by
    rw [abs_div, abs_of_pos h₂, div_le_one h₂]
    linarith [abs_sin_le_one x, neg_one_le_cos x]
  unfold g
  linarith [abs_add_le (exp x / (1 + exp x)) (sin x / (3 + cos x))]

/-- 問2 (3) 別解（微分方程式の解の一意性）：f(x) = (3 + cos x)/(1 + eˣ)。f と右辺はどちらも
微分方程式 y' = -g(x)y の y(0) = 2 を満たす解で，|g| ≤ 2 から -g(x)y は y について
リプシッツ連続なので，解は一意である。 -/
theorem part2_3 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) : f x = (3 + cos x) / (1 + exp x) := by
  have hv (t : ℝ) : LipschitzOnWith 2 (fun y ↦ -g t * y) Set.univ := by
    refine LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ ?_
    rw [dist_eq, dist_eq, ← mul_sub, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (abs_g_le t) (abs_nonneg _)
  refine congrFun (ODE_solution_unique_univ (t₀ := 0) hv
    (fun t ↦ ⟨part2_1 hf t, Set.mem_univ _⟩)
    (fun t ↦ ⟨hasDerivAt_answer t, Set.mem_univ _⟩) ?_) x
  rw [hf.2.1]
  norm_num

end Alt.OdeUniqueness

namespace Alt.Substitution

/-- 問3 別解（置換積分）：I = ∫_{-π}^{π} f(x) dx = 3π。x = -t と置換すると I = ∫_{-π}^{π} f(-x) dx
なので，2I = ∫_{-π}^{π} (f(x) + f(-x)) dx = ∫_{-π}^{π} (3 + cos x) dx = 6π。 -/
theorem part3 {f : ℝ → ℝ} (hf : IsF f) : ∫ x in -π..π, f x = 3 * π := by
  have hc := hf.1
  have hneg : ∫ x in -π..π, f (-x) = ∫ x in -π..π, f x := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hc' : Continuous fun x ↦ f (-x) := by fun_prop
  have hadd : (∫ x in -π..π, f x) + ∫ x in -π..π, f (-x) = 6 * π := by
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (hc'.intervalIntegrable _ _)]
    simp only [add_comp_neg hf]
    rw [integral_three_add_cos, sin_neg, sin_pi]
    ring
  linarith

end Alt.Substitution

end NyushiMath.NMS.Y2025.Medicine.Problem04
