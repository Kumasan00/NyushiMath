module

public import Mathlib

/-!
# 大阪大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Science.Problem04

open Filter Topology Real

/-- 関数 f(x) = e^{-x} cos x。 -/
noncomputable def f (x : ℝ) : ℝ := exp (-x) * cos x

/-- 0 ≤ x ≤ π/2 のとき 0 ≤ cos x ≤ 1，0 < e^{-x} ≤ 1 より f(x) ≤ 1。 -/
theorem f_le_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) : f x ≤ 1 := by
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx₁⟩
  have he : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
  unfold f
  nlinarith [cos_le_one x, exp_pos (-x)]

/-- g(x) = f(x) + x とおくと g'(x) = 1 - e^{-x}(cos x + sin x)。 -/
theorem hasDerivAt_f_add (x : ℝ) :
    HasDerivAt (fun x ↦ f x + x) (1 - exp (-x) * (cos x + sin x)) x := by
  have h : HasDerivAt f _ x := ((hasDerivAt_neg x).exp).mul (hasDerivAt_cos x)
  exact (h.add (hasDerivAt_id' x)).congr_deriv (by ring)

/-- g'(x) = 1 - e^{-x}(cos x + sin x) を微分すると g''(x) = 2e^{-x} sin x。 -/
theorem hasDerivAt_deriv_f_add (x : ℝ) :
    HasDerivAt (fun x ↦ 1 - exp (-x) * (cos x + sin x)) (2 * exp (-x) * sin x) x := by
  have h := ((hasDerivAt_neg x).exp).mul ((hasDerivAt_cos x).add (hasDerivAt_sin x))
  exact ((hasDerivAt_const x (1 : ℝ)).sub h).congr_deriv (by simp only [Pi.add_apply]; ring)

/-- 0 ≤ x ≤ π/2 のとき g''(x) = 2e^{-x} sin x ≥ 0。 -/
theorem deriv2_nonneg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) :
    0 ≤ 2 * exp (-x) * sin x := by
  have := sin_nonneg_of_nonneg_of_le_pi hx₀ (by linarith [pi_pos])
  positivity

/-- 0 ≤ x ≤ π/2 で g' は単調増加なので，g'(x) ≥ g'(0) = 0。 -/
theorem deriv_f_add_nonneg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) :
    0 ≤ 1 - exp (-x) * (cos x + sin x) := by
  have hmono : MonotoneOn (fun x ↦ 1 - exp (-x) * (cos x + sin x)) (Set.Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
      (fun y _ ↦ (hasDerivAt_deriv_f_add y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hasDerivAt_deriv_f_add y).differentiableAt.differentiableWithinAt)
      fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hasDerivAt_deriv_f_add y).deriv]
    exact deriv2_nonneg hy.1.le hy.2.le
  have h := hmono ⟨le_rfl, by positivity⟩ ⟨hx₀, hx₁⟩ hx₀
  simpa using h

/-- 0 ≤ x ≤ π/2 で g は単調増加なので，g(x) ≥ g(0) = 1，すなわち 1 - x ≤ f(x)。 -/
theorem one_sub_le_f {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) : 1 - x ≤ f x := by
  have hmono : MonotoneOn (fun x ↦ f x + x) (Set.Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
      (fun y _ ↦ (hasDerivAt_f_add y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hasDerivAt_f_add y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(hasDerivAt_f_add y).deriv]
    exact deriv_f_add_nonneg hy.1.le hy.2.le
  have h := hmono ⟨le_rfl, by positivity⟩ ⟨hx₀, hx₁⟩ hx₀
  simp only [f, neg_zero, exp_zero, cos_zero] at h
  unfold f
  linarith

/-- (1) 0 ≤ x ≤ π/2 のとき 1 - x ≤ f(x) ≤ 1。 -/
theorem part1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) : 1 - x ≤ f x ∧ f x ≤ 1 :=
  ⟨one_sub_le_f hx₀ hx₁, f_le_one hx₀ hx₁⟩

/-- (2) の I(a) = ∫_0^a (x + a) f(x)/(x² + a²) dx（問題文では 0 < a ≤ π/2 に対して定める）。 -/
noncomputable def I (a : ℝ) : ℝ := ∫ x in 0..a, (x + a) * f x / (x ^ 2 + a ^ 2)

/-- 0 < a のとき ∫_0^a x/(x² + a²) dx = [(1/2) log(x² + a²)]_0^a = (1/2) log 2。 -/
theorem integral_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, x / (x ^ 2 + a ^ 2) = 1 / 2 * log 2 := by
  have ha2 : a ^ 2 ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ 1 / 2 * log (x ^ 2 + a ^ 2))]
  · have : a ^ 2 + a ^ 2 = 2 * a ^ 2 := by ring
    rw [this, log_mul two_ne_zero ha2, zero_pow two_ne_zero, zero_add]
    ring
  · intro x _
    have : x ^ 2 + a ^ 2 ≠ 0 := by positivity
    convert (((hasDerivAt_pow 2 x).add_const (a ^ 2)).log this).const_mul (1 / 2) using 1
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop (disch := intro; positivity)

/-- 0 < a のとき，x = a tan θ と置換して ∫_0^a a/(x² + a²) dx = ∫_0^{π/4} dθ = π/4。 -/
theorem integral_const_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, a / (x ^ 2 + a ^ 2) = π / 4 := by
  have hcos : ∀ θ ∈ Set.uIcc 0 (π / 4), 0 < cos θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le (by positivity)] at hθ
    exact cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 4)
    (f := fun θ ↦ a * tan θ) (f' := fun θ ↦ a * (1 / cos θ ^ 2))
    (g := fun x ↦ a / (x ^ 2 + a ^ 2))
    (fun θ hθ ↦ (hasDerivAt_tan (hcos θ hθ).ne').const_mul a)
    (continuousOn_const.mul (continuousOn_const.div (continuous_cos.pow 2).continuousOn
      fun θ hθ ↦ pow_ne_zero 2 (hcos θ hθ).ne'))
    (by fun_prop (disch := intro; positivity))
  simp only [tan_zero, mul_zero, tan_pi_div_four, mul_one] at hsub
  rw [← hsub, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
  · simp
  · intro θ hθ
    have hc := (hcos θ hθ).ne'
    simp only [Function.comp, tan_eq_sin_div_cos]
    field_simp
    nlinarith [sin_sq_add_cos_sq θ]

/-- 0 < a のとき J(a) = ∫_0^a (x + a)/(x² + a²) dx = π/4 + (1/2) log 2。 -/
theorem integral_add_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, (x + a) / (x ^ 2 + a ^ 2) = π / 4 + 1 / 2 * log 2 := by
  simp_rw [add_div]
  rw [intervalIntegral.integral_add, integral_div_sq_add_sq ha,
    integral_const_div_sq_add_sq ha]
  · ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro; positivity)

/-- 0 ≤ x ≤ a ≤ π/2 のとき，(1) と 1 - a ≤ 1 - x より 1 - a ≤ f(x) ≤ 1。 -/
theorem bound_f {a x : ℝ} (ha₁ : a ≤ π / 2) (hx : x ∈ Set.Icc 0 a) :
    1 - a ≤ f x ∧ f x ≤ 1 := by
  have h := part1 x hx.1 (hx.2.trans ha₁)
  exact ⟨by linarith [hx.2, h.1], h.2⟩

/-- 0 < a ≤ π/2 のとき，(x + a)/(x² + a²) > 0 を掛けて積分すると
(1 - a) J(a) ≤ I(a) ≤ J(a)。 -/
theorem I_mem_Icc {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) :
    (1 - a) * (∫ x in (0 : ℝ)..a, (x + a) / (x ^ 2 + a ^ 2)) ≤ I a ∧
      I a ≤ ∫ x in (0 : ℝ)..a, (x + a) / (x ^ 2 + a ^ 2) := by
  have hint₁ : IntervalIntegrable (fun x ↦ (x + a) / (x ^ 2 + a ^ 2)) MeasureTheory.volume 0 a :=
    by apply Continuous.intervalIntegrable; fun_prop (disch := intro; positivity)
  have hint₂ : IntervalIntegrable (fun x ↦ (x + a) * f x / (x ^ 2 + a ^ 2))
      MeasureTheory.volume 0 a := by
    apply Continuous.intervalIntegrable; unfold f; fun_prop (disch := intro; positivity)
  constructor
  · rw [← intervalIntegral.integral_const_mul, I]
    refine intervalIntegral.integral_mono_on ha₀.le (hint₁.const_mul _) hint₂ fun x hx ↦ ?_
    have : 0 < x ^ 2 + a ^ 2 := by positivity
    rw [mul_div_assoc', div_le_div_iff_of_pos_right this]
    nlinarith [(bound_f ha₁ hx).1, hx.1]
  · rw [I]
    refine intervalIntegral.integral_mono_on ha₀.le hint₂ hint₁ fun x hx ↦ ?_
    have : 0 < x ^ 2 + a ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right this]
    nlinarith [(bound_f ha₁ hx).2, hx.1]

/-- (2) a → +0 のとき I(a) → π/4 + (1/2) log 2。 -/
theorem part2 : Tendsto I (𝓝[>] 0) (𝓝 (π / 4 + 1 / 2 * log 2)) := by
  have hlim : Tendsto (fun a ↦ (1 - a) * (π / 4 + 1 / 2 * log 2)) (𝓝[>] 0)
      (𝓝 (π / 4 + 1 / 2 * log 2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous (fun a : ℝ ↦ (1 - a) * (π / 4 + 1 / 2 * log 2)) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioc 0 (π / 2) :=
    Ioc_mem_nhdsGT (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with a ha
    rw [← integral_add_div_sq_add_sq ha.1]
    exact (I_mem_Icc ha.1 ha.2).1
  · filter_upwards [hev] with a ha
    rw [← integral_add_div_sq_add_sq ha.1]
    exact (I_mem_Icc ha.1 ha.2).2


namespace Alt.FirstDerivative

/-- x ≥ 0 のとき cos x + sin x ≤ 1 + x ≤ e^x。 -/
theorem cos_add_sin_le_exp {x : ℝ} (hx : 0 ≤ x) : cos x + sin x ≤ exp x := by
  linarith [cos_le_one x, sin_le hx, add_one_le_exp x]

/-- x ≥ 0 のとき g'(x) = 1 - e^{-x}(cos x + sin x) ≥ 0。 -/
theorem deriv_f_add_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - exp (-x) * (cos x + sin x) := by
  have h := mul_le_mul_of_nonneg_left (cos_add_sin_le_exp hx) (exp_pos (-x)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

/-- x ≥ 0 で g(x) = f(x) + x は単調増加なので g(x) ≥ g(0) = 1，すなわち 1 - x ≤ f(x)。 -/
theorem one_sub_le_f {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ f x := by
  have hmono : MonotoneOn (fun x ↦ f x + x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hasDerivAt_f_add y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hasDerivAt_f_add y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hasDerivAt_f_add y).deriv]
    exact Alt.FirstDerivative.deriv_f_add_nonneg (le_of_lt hy)
  have h := hmono (Set.mem_Ici.2 le_rfl) hx hx
  simp only [f, neg_zero, exp_zero, cos_zero] at h
  unfold f
  linarith

/-- (1) 別解（第1次導関数）：0 ≤ x ≤ π/2 のとき 1 - x ≤ f(x) ≤ 1。 -/
theorem part1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) : 1 - x ≤ f x ∧ f x ≤ 1 :=
  ⟨Alt.FirstDerivative.one_sub_le_f hx₀, f_le_one hx₀ hx₁⟩

end Alt.FirstDerivative

namespace Alt.ExpMul

/-- 1 - x ≤ f(x) の両辺に e^x を掛けた cos x - e^x(1 - x) ≥ 0 を考え，
h(x) = cos x - e^x(1 - x) とおくと h'(x) = -sin x + x e^x。 -/
theorem hasDerivAt_h (x : ℝ) :
    HasDerivAt (fun x ↦ cos x - exp x * (1 - x)) (-sin x + x * exp x) x := by
  have h := (hasDerivAt_exp x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))
  exact ((hasDerivAt_cos x).sub h).congr_deriv (by simp only [Pi.sub_apply]; ring)

/-- x ≥ 0 のとき e^x ≥ 1，sin x ≤ x より h'(x) ≥ x - sin x ≥ 0。 -/
theorem deriv_h_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ -sin x + x * exp x := by
  have he : 1 ≤ exp x := one_le_exp hx
  nlinarith [sin_le hx]

/-- x ≥ 0 で h は単調増加なので h(x) ≥ h(0) = 0，すなわち e^x(1 - x) ≤ cos x。 -/
theorem exp_mul_le_cos {x : ℝ} (hx : 0 ≤ x) : exp x * (1 - x) ≤ cos x := by
  have hmono : MonotoneOn (fun x ↦ cos x - exp x * (1 - x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hasDerivAt_h y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hasDerivAt_h y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hasDerivAt_h y).deriv]
    exact deriv_h_nonneg (le_of_lt hy)
  have h := hmono (Set.mem_Ici.2 le_rfl) hx hx
  simp only [cos_zero, exp_zero, sub_zero, mul_one, sub_self] at h
  linarith

/-- e^x(1 - x) ≤ cos x の両辺に e^{-x} > 0 を掛けて 1 - x ≤ f(x)。 -/
theorem one_sub_le_f {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ f x := by
  have h := mul_le_mul_of_nonneg_left (exp_mul_le_cos hx) (exp_pos (-x)).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at h
  exact h

/-- (1) 別解（e^x を掛ける）：0 ≤ x ≤ π/2 のとき 1 - x ≤ f(x) ≤ 1。 -/
theorem part1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) : 1 - x ≤ f x ∧ f x ≤ 1 :=
  ⟨Alt.ExpMul.one_sub_le_f hx₀, f_le_one hx₀ hx₁⟩

end Alt.ExpMul

namespace Alt.Scaling

/-- x = at と置換すると I(a) = ∫_0^1 (t + 1) f(at)/(t² + 1) dt。 -/
theorem I_eq {a : ℝ} (ha : 0 < a) :
    I a = ∫ t in (0 : ℝ)..1, (t + 1) * f (a * t) / (t ^ 2 + 1) := by
  have h (t : ℝ) : (t + 1) * f (a * t) / (t ^ 2 + 1) =
      a * ((a * t + a) * f (a * t) / ((a * t) ^ 2 + a ^ 2)) := by
    have : t ^ 2 + 1 ≠ 0 := by positivity
    field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x ↦ (x + a) * f x / (x ^ 2 + a ^ 2)) ha.ne']
  simp [I, ha.ne']

/-- ∫_0^1 t/(t² + 1) dt = (1/2) log 2。 -/
theorem integral_div_sq_add_one :
    ∫ t in (0 : ℝ)..1, t / (t ^ 2 + 1) = 1 / 2 * log 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ 1 / 2 * log (t ^ 2 + 1))]
  · norm_num
  · intro t _
    have : t ^ 2 + 1 ≠ 0 := by positivity
    convert (((hasDerivAt_pow 2 t).add_const 1).log this).const_mul (1 / 2) using 1
    field_simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop (disch := intro; positivity)

/-- ∫_0^1 1/(t² + 1) dt = arctan 1 = π/4。 -/
theorem integral_one_div_sq_add_one :
    ∫ t in (0 : ℝ)..1, 1 / (t ^ 2 + 1) = π / 4 := by
  simp_rw [add_comm _ (1 : ℝ)]
  rw [integral_one_div_one_add_sq, arctan_one, arctan_zero, sub_zero]

/-- ∫_0^1 (t + 1)/(t² + 1) dt = π/4 + (1/2) log 2。 -/
theorem integral_add_div_sq_add_one :
    ∫ t in (0 : ℝ)..1, (t + 1) / (t ^ 2 + 1) = π / 4 + 1 / 2 * log 2 := by
  simp_rw [add_div]
  rw [intervalIntegral.integral_add, integral_div_sq_add_one, integral_one_div_sq_add_one]
  · ring
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro; positivity)

/-- 0 ≤ t ≤ 1，0 < a ≤ π/2 のとき 0 ≤ at ≤ π/2 なので，(1) より 1 - at ≤ f(at) ≤ 1。 -/
theorem bound_f_mul {a t : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 - a * t ≤ f (a * t) ∧ f (a * t) ≤ 1 :=
  part1 (a * t) (mul_nonneg ha₀.le ht.1) (by nlinarith [ht.1, ht.2])

/-- 0 < a ≤ π/2 のとき I(a) ≤ ∫_0^1 (t + 1)/(t² + 1) dt。 -/
theorem I_le {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) :
    I a ≤ ∫ t in (0 : ℝ)..1, (t + 1) / (t ^ 2 + 1) := by
  rw [I_eq ha₀]
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
  · apply Continuous.intervalIntegrable
    unfold f
    fun_prop (disch := intro; positivity)
  · apply Continuous.intervalIntegrable
    fun_prop (disch := intro; positivity)
  · have : 0 < t ^ 2 + 1 := by positivity
    rw [div_le_div_iff_of_pos_right this]
    nlinarith [(bound_f_mul ha₀ ha₁ ht).2, ht.1]

/-- 0 < a ≤ π/2 のとき
∫_0^1 (t + 1)/(t² + 1) dt - a ∫_0^1 t(t + 1)/(t² + 1) dt ≤ I(a)。 -/
theorem le_I {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) :
    (∫ t in (0 : ℝ)..1, (t + 1) / (t ^ 2 + 1)) -
      a * ∫ t in (0 : ℝ)..1, t * (t + 1) / (t ^ 2 + 1) ≤ I a := by
  rw [I_eq ha₀, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
    · apply Continuous.intervalIntegrable
      fun_prop (disch := intro; positivity)
    · apply Continuous.intervalIntegrable
      unfold f
      fun_prop (disch := intro; positivity)
    · have : 0 < t ^ 2 + 1 := by positivity
      rw [mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right this]
      nlinarith [(bound_f_mul ha₀ ha₁ ht).1, ht.1]
  all_goals
    apply Continuous.intervalIntegrable
    fun_prop (disch := intro; positivity)

/-- (2) 別解（x = at と置換）：a → +0 のとき I(a) → π/4 + (1/2) log 2。 -/
theorem part2 : Tendsto I (𝓝[>] 0) (𝓝 (π / 4 + 1 / 2 * log 2)) := by
  have hlim : Tendsto (fun a ↦ (π / 4 + 1 / 2 * log 2) -
      a * ∫ t in (0 : ℝ)..1, t * (t + 1) / (t ^ 2 + 1)) (𝓝[>] 0)
      (𝓝 (π / 4 + 1 / 2 * log 2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous (fun a : ℝ ↦ (π / 4 + 1 / 2 * log 2) -
        a * ∫ t in (0 : ℝ)..1, t * (t + 1) / (t ^ 2 + 1)) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioc 0 (π / 2) :=
    Ioc_mem_nhdsGT (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with a ha
    rw [← integral_add_div_sq_add_one]
    exact le_I ha.1 ha.2
  · filter_upwards [hev] with a ha
    rw [← integral_add_div_sq_add_one]
    exact I_le ha.1 ha.2

end Alt.Scaling

namespace Alt.ErrorBound

/-- 0 ≤ x ≤ a のとき ax ≤ a² より x(x + a) ≤ x² + a²。 -/
theorem mul_add_le_sq_add_sq {a x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ a) :
    x * (x + a) ≤ x ^ 2 + a ^ 2 := by
  nlinarith

/-- 0 < a ≤ π/2 のとき，0 ≤ x ≤ a で (1) の 1 - x ≤ f(x) を使うと
(x + a) f(x)/(x² + a²) ≥ (x + a)/(x² + a²) - x(x + a)/(x² + a²) ≥ (x + a)/(x² + a²) - 1 なので，
積分して J(a) - a ≤ I(a)。 -/
theorem le_I {a : ℝ} (ha₀ : 0 < a) (ha₁ : a ≤ π / 2) :
    (∫ x in (0 : ℝ)..a, (x + a) / (x ^ 2 + a ^ 2)) - a ≤ I a := by
  have hint₁ : IntervalIntegrable (fun x ↦ (x + a) / (x ^ 2 + a ^ 2)) MeasureTheory.volume 0 a :=
    by apply Continuous.intervalIntegrable; fun_prop (disch := intro; positivity)
  have hint₂ : IntervalIntegrable (fun x ↦ (x + a) * f x / (x ^ 2 + a ^ 2))
      MeasureTheory.volume 0 a := by
    apply Continuous.intervalIntegrable; unfold f; fun_prop (disch := intro; positivity)
  have h : (∫ x in (0 : ℝ)..a, (x + a) / (x ^ 2 + a ^ 2)) - a =
      ∫ x in (0 : ℝ)..a, ((x + a) / (x ^ 2 + a ^ 2) - 1) := by
    rw [intervalIntegral.integral_sub hint₁ intervalIntegrable_const]
    simp
  rw [h, I]
  refine intervalIntegral.integral_mono_on ha₀.le (hint₁.sub intervalIntegrable_const) hint₂
    fun x hx ↦ ?_
  have hd : 0 < x ^ 2 + a ^ 2 := by positivity
  have hf := (part1 x hx.1 (hx.2.trans ha₁)).1
  have hxa : 0 ≤ x + a := by linarith [hx.1]
  rw [div_sub_one hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith [mul_add_le_sq_add_sq hx.1 hx.2, mul_le_mul_of_nonneg_left hf hxa]

/-- (2) 別解（1 - x による評価と誤差の積分の評価）：a → +0 のとき I(a) → π/4 + (1/2) log 2。 -/
theorem part2 : Tendsto I (𝓝[>] 0) (𝓝 (π / 4 + 1 / 2 * log 2)) := by
  have hlim : Tendsto (fun a ↦ (π / 4 + 1 / 2 * log 2) - a) (𝓝[>] 0)
      (𝓝 (π / 4 + 1 / 2 * log 2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous (fun a : ℝ ↦ (π / 4 + 1 / 2 * log 2) - a) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.Ioc 0 (π / 2) :=
    Ioc_mem_nhdsGT (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with a ha
    rw [← integral_add_div_sq_add_sq ha.1]
    exact le_I ha.1 ha.2
  · filter_upwards [hev] with a ha
    rw [← integral_add_div_sq_add_sq ha.1]
    exact (I_mem_Icc ha.1 ha.2).2

end Alt.ErrorBound

namespace Alt.ParametricIntegral

/-- G(a) = ∫_0^1 (t + 1) f(at)/(t² + 1) dt は a について連続。 -/
theorem continuous_integral :
    Continuous fun a : ℝ ↦ ∫ t in (0 : ℝ)..1, (t + 1) * f (a * t) / (t ^ 2 + 1) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold f
  fun_prop (disch := intro; positivity)

/-- G(0) = ∫_0^1 (t + 1) f(0)/(t² + 1) dt = ∫_0^1 (t + 1)/(t² + 1) dt。 -/
theorem integral_at_zero :
    ∫ t in (0 : ℝ)..1, (t + 1) * f (0 * t) / (t ^ 2 + 1) =
      ∫ t in (0 : ℝ)..1, (t + 1) / (t ^ 2 + 1) := by
  simp [f]

/-- (2) 別解（パラメータを含む積分の連続性）：a → +0 のとき I(a) → π/4 + (1/2) log 2。 -/
theorem part2 : Tendsto I (𝓝[>] 0) (𝓝 (π / 4 + 1 / 2 * log 2)) := by
  have h := (continuous_integral.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [integral_at_zero, Alt.Scaling.integral_add_div_sq_add_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (Alt.Scaling.I_eq ha).symm

end Alt.ParametricIntegral

end NyushiMath.Osaka.Y2026.Science.Problem04
