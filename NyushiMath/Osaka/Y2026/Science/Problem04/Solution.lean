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
    exact deriv_f_add_nonneg (le_of_lt hy)
  have h := hmono (Set.mem_Ici.2 le_rfl) hx hx
  simp only [f, neg_zero, exp_zero, cos_zero] at h
  unfold f
  linarith

/-- (1) 0 ≤ x ≤ π/2 のとき 1 - x ≤ f(x) ≤ 1。 -/
theorem part1 (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ π / 2) : 1 - x ≤ f x ∧ f x ≤ 1 :=
  ⟨one_sub_le_f hx₀, f_le_one hx₀ hx₁⟩

/-- (2) の I(a) = ∫_0^a (x + a) f(x)/(x² + a²) dx（問題文では 0 < a ≤ π/2 に対して定める）。 -/
noncomputable def I (a : ℝ) : ℝ := ∫ x in 0..a, (x + a) * f x / (x ^ 2 + a ^ 2)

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

/-- (2) a → +0 のとき I(a) → π/4 + (1/2) log 2。 -/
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

end NyushiMath.Osaka.Y2026.Science.Problem04
