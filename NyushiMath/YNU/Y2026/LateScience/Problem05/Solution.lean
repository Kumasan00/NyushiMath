module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem05

open Filter Topology Real

/-- (1) (i) α > 0 のとき，任意の x ≥ 0 に対して 1/α - x/α² ≤ 1/(α + x) ≤ 1/α。 -/
theorem part1_1 (α : ℝ) (hα : 0 < α) (x : ℝ) (hx : 0 ≤ x) :
    1 / α - x / α ^ 2 ≤ 1 / (α + x) ∧ 1 / (α + x) ≤ 1 / α := by
  have hax : 0 < α + x := by linarith
  constructor
  · have : 1 / (α + x) - (1 / α - x / α ^ 2) = x ^ 2 / (α ^ 2 * (α + x)) := by
      field_simp; ring
    have : 0 ≤ x ^ 2 / (α ^ 2 * (α + x)) := by positivity
    linarith
  · exact one_div_le_one_div_of_le hα (by linarith)

/-- α + x > 0 のとき，log(α + x) の導関数は 1/(α + x)。 -/
theorem hasDerivAt_log_add (α : ℝ) {x : ℝ} (hax : 0 < α + x) :
    HasDerivAt (fun x ↦ log (α + x)) (1 / (α + x)) x := by
  simpa [one_div] using ((hasDerivAt_id x).const_add α).log hax.ne'

/-- (1) (ii) f(x) = log(α + x) - log α - x/α は x ≥ 0 で減少する（f'(x) = 1/(α + x) - 1/α ≤ 0）。 -/
theorem antitoneOn_log_sub_div (α : ℝ) (hα : 0 < α) :
    AntitoneOn (fun x ↦ log (α + x) - log α - x / α) (Set.Ici 0) := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x ↦ log (α + x) - log α - x / α)
      (1 / (α + x) - 1 / α) x := by
    intro x hx
    have hax : 0 < α + x := by simp at hx; linarith
    exact ((hasDerivAt_log_add α hax).sub_const (log α)).sub ((hasDerivAt_id x).div_const α)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    linarith [(part1_1 α hα x (interior_subset hx)).2]

/-- (1) (ii) g(x) = log(α + x) - log α - (x/α - x²/(2α²)) は x ≥ 0 で増加する
（g'(x) = 1/(α + x) - (1/α - x/α²) ≥ 0）。 -/
theorem monotoneOn_log_sub_quad (α : ℝ) (hα : 0 < α) :
    MonotoneOn (fun x ↦ log (α + x) - log α - (x / α - x ^ 2 / (2 * α ^ 2))) (Set.Ici 0) := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x ↦ log (α + x) - log α - (x / α - x ^ 2 / (2 * α ^ 2)))
      (1 / (α + x) - (1 / α - x / α ^ 2)) x := by
    intro x hx
    have hax : 0 < α + x := by simp at hx; linarith
    have := ((hasDerivAt_log_add α hax).sub_const (log α)).sub
      (((hasDerivAt_id x).div_const α).sub ((hasDerivAt_pow 2 x).div_const (2 * α ^ 2)))
    convert this using 1
    · rfl
    · field_simp
      norm_num
      ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    linarith [(part1_1 α hα x (interior_subset hx)).1]

/-- (1) (ii) α > 0 のとき，任意の x ≥ 0 に対して
x/α - x²/(2α²) ≤ log(α + x) - log α ≤ x/α。 -/
theorem part1_2 (α : ℝ) (hα : 0 < α) (x : ℝ) (hx : 0 ≤ x) :
    x / α - x ^ 2 / (2 * α ^ 2) ≤ log (α + x) - log α ∧ log (α + x) - log α ≤ x / α := by
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := Set.self_mem_Ici
  have hx' : x ∈ Set.Ici (0 : ℝ) := hx
  have h1 := antitoneOn_log_sub_div α hα h0 hx' hx
  have h2 := monotoneOn_log_sub_quad α hα h0 hx' hx
  simp only [add_zero, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h1 h2
  constructor <;> linarith

/-- n → ∞ のとき c/((n + 1)a) → 0（a > 0）。 -/
theorem tendsto_div_succ_mul (c a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ c / ((n + 1) * a)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Tendsto.atTop_mul_const ha (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

/-- (1) (ii) で x を xⁿ とすると，x ≥ 0 で
log α + xⁿ/α - x²ⁿ/(2α²) ≤ log(α + xⁿ) ≤ log α + xⁿ/α。 -/
theorem log_add_pow_bounds (α : ℝ) (hα : 0 < α) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    log α + x ^ n / α - x ^ (2 * n) / (2 * α ^ 2) ≤ log (α + x ^ n) ∧
      log (α + x ^ n) ≤ log α + x ^ n / α := by
  have h := part1_2 α hα (x ^ n) (pow_nonneg hx n)
  rw [← pow_mul, mul_comm n 2] at h
  constructor <;> linarith [h.1, h.2]

/-- ∫₀¹ (log α + xⁿ/α) dx = log α + 1/((n + 1)α)。 -/
theorem integral_upper_part2 (α : ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (log α + x ^ n / α) = log α + 1 / ((n + 1) * α) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_div,
    integral_pow]
  simp
  ring

/-- ∫₀¹ (log α + xⁿ/α - x²ⁿ/(2α²)) dx = log α + 1/((n + 1)α) - 1/((2n + 1)·2α²)。 -/
theorem integral_lower_part2 (α : ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (log α + x ^ n / α - x ^ (2 * n) / (2 * α ^ 2)) =
      log α + 1 / ((n + 1) * α) - 1 / ((2 * n + 1) * (2 * α ^ 2)) := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_upper_part2,
    intervalIntegral.integral_div, integral_pow]
  simp
  ring

/-- log(α + xⁿ) は 0 ≤ x ≤ 1 で積分できる。 -/
theorem intervalIntegrable_log_add_pow (α : ℝ) (hα : 0 < α) (n : ℕ) :
    IntervalIntegrable (fun x ↦ log (α + x ^ n)) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.log (by fun_prop)
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have := pow_nonneg hx.1 n
  positivity

/-- (2) α > 0 のとき，lim_{n→∞} ∫₀¹ log(α + xⁿ) dx = log α。 -/
theorem part2 (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, log (α + x ^ n)) atTop (𝓝 (log α)) := by
  have hlo : Tendsto (fun n : ℕ ↦ log α + 1 / ((n + 1) * α) - 1 / ((2 * n + 1) * (2 * α ^ 2)))
      atTop (𝓝 (log α)) := by
    have h2 : Tendsto (fun n : ℕ ↦ 1 / ((2 * n + 1) * (2 * α ^ 2))) atTop (𝓝 0) := by
      exact tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const (by positivity)
        (tendsto_atTop_add_const_right _ 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)))
    simpa using (tendsto_const_nhds.add (tendsto_div_succ_mul 1 α hα)).sub h2
  have hup : Tendsto (fun n : ℕ ↦ log α + 1 / ((n + 1) * α)) atTop (𝓝 (log α)) := by
    simpa using tendsto_const_nhds.add (tendsto_div_succ_mul 1 α hα)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [← integral_lower_part2]
    exact intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (intervalIntegrable_log_add_pow α hα n)
      fun x hx ↦ (log_add_pow_bounds α hα n hx.1).1
  · rw [← integral_upper_part2]
    exact intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_log_add_pow α hα n) (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun x hx ↦ (log_add_pow_bounds α hα n hx.1).2

/-- 定積分 Iₙ = ∫₀¹ 1/(α + xⁿ) dx（問題文では n = 1, 2, 3, … に対して定める。主張では
n → ∞ の極限でだけ使うので，n = 0 での値は主張に影響しない）。 -/
noncomputable def I (α : ℝ) (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, 1 / (α + x ^ n)

/-- 1/(α + xⁿ) は 0 ≤ x ≤ 1 で積分できる。 -/
theorem intervalIntegrable_one_div_add_pow (α : ℝ) (hα : 0 < α) (n : ℕ) :
    IntervalIntegrable (fun x ↦ 1 / (α + x ^ n)) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.div (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ α + x ^ n) continuousOn_const
    (by fun_prop) ?_
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have := pow_nonneg hx.1 n
  positivity

/-- ∫₀¹ (1/α - xⁿ/α²) dx = 1/α - 1/((n + 1)α²)。 -/
theorem integral_lower_part3 (α : ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 / α - x ^ n / α ^ 2) = 1 / α - 1 / ((n + 1) * α ^ 2) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_div,
    integral_pow]
  simp
  ring

/-- (3) α > 0 のとき，lim_{n→∞} Iₙ = 1/α。 -/
theorem part3 (α : ℝ) (hα : 0 < α) : Tendsto (fun n ↦ I α n) atTop (𝓝 (1 / α)) := by
  have hlo : Tendsto (fun n : ℕ ↦ 1 / α - 1 / ((n + 1) * α ^ 2)) atTop (𝓝 (1 / α)) := by
    simpa using tendsto_const_nhds.sub (tendsto_div_succ_mul 1 (α ^ 2) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [I, ← integral_lower_part3]
    exact intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) (intervalIntegrable_one_div_add_pow α hα n)
      fun x hx ↦ (part1_1 α hα _ (pow_nonneg hx.1 n)).1
  · have : ∫ _ in (0 : ℝ)..1, 1 / α = 1 / α := by simp
    rw [I, ← this]
    exact intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_one_div_add_pow α hα n) intervalIntegrable_const
      fun x hx ↦ (part1_1 α hα _ (pow_nonneg hx.1 n)).2

/-- n(1/α - Iₙ) = ∫₀¹ nxⁿ/(α(α + xⁿ)) dx。 -/
theorem mul_sub_I_eq (α : ℝ) (hα : 0 < α) (n : ℕ) :
    n * (1 / α - I α n) = ∫ x in (0 : ℝ)..1, n * x ^ n / (α * (α + x ^ n)) := by
  have h1 : ∫ _ in (0 : ℝ)..1, 1 / α = 1 / α := by simp
  rw [I, ← h1, ← intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegrable_one_div_add_pow α hα n), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  have : 0 < α + x ^ n := by have := pow_nonneg hx.1 n; positivity
  field_simp
  ring

/-- xⁿ = y と置換すると，n ≥ 1 のとき ∫₀¹ nxⁿ/(α(α + xⁿ)) dx = ∫₀¹ y^(1/n)/(α(α + y)) dy。 -/
theorem integral_subst (α : ℝ) (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, n * x ^ n / (α * (α + x ^ n)) =
      ∫ y in (0 : ℝ)..1, y ^ (1 / n : ℝ) / (α * (α + y)) := by
  have key := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1) (f := fun x ↦ x ^ n)
    (f' := fun x ↦ n * x ^ (n - 1)) (g := fun y ↦ y ^ (1 / n : ℝ) / (α * (α + y)))
    (fun x _ ↦ hasDerivAt_pow n x) (by fun_prop) ?_
  · simp only [ne_eq, hn, not_false_eq_true, zero_pow, one_pow] at key
    rw [← key]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [Function.comp_apply, one_div, pow_rpow_inv_natCast hx.1 hn]
    rw [← mul_pow_sub_one hn x]
    ring
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hxn := pow_nonneg hx.1 n
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div (f := fun y : ℝ ↦ y ^ (1 / n : ℝ)) (g := fun y ↦ α * (α + y)) ?_
      (by fun_prop) (by positivity)
    exact Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))

/-- ∫₀¹ 1/(α + y) dy = log((α + 1)/α)。 -/
theorem integral_one_div_add (α : ℝ) (hα : 0 < α) :
    ∫ y in (0 : ℝ)..1, 1 / (α + y) = log ((α + 1) / α) := by
  rw [intervalIntegral.integral_comp_add_left (fun y ↦ 1 / y) α, add_zero,
    integral_one_div_of_pos hα (by linarith)]

/-- ∫₀¹ (1 - y^(1/n))/α dy = 1/α - n/((n + 1)α)。 -/
theorem integral_one_sub_rpow_div (α : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ∫ y in (0 : ℝ)..1, (1 - y ^ (1 / n : ℝ)) / α = 1 / α - n / ((n + 1) * α) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hr : -1 < (1 / n : ℝ) := by
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_rpow' hr),
    integral_rpow (Or.inl hr), Real.zero_rpow (by positivity)]
  simp
  field_simp
  ring

/-- n ≥ 1，0 ≤ y ≤ 1 で 0 ≤ (1 - y^(1/n))/(α + y) ≤ (1 - y^(1/n))/α。 -/
theorem one_sub_rpow_div_bounds (α : ℝ) (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 - y ^ (1 / n : ℝ)) / (α + y) ∧
      (1 - y ^ (1 / n : ℝ)) / (α + y) ≤ (1 - y ^ (1 / n : ℝ)) / α := by
  have hn' : (0 : ℝ) < n := by positivity
  have h1 : 0 ≤ 1 - y ^ (1 / n : ℝ) := sub_nonneg.2 (rpow_le_one hy.1 hy.2 (by positivity))
  have hay : 0 < α + y := by linarith [hy.1]
  exact ⟨div_nonneg h1 hay.le, div_le_div_of_nonneg_left h1 hα (by linarith [hy.1])⟩

/-- n ≥ 1 のとき，(1 - y^(1/n))/(α + y) は 0 ≤ y ≤ 1 で積分できる。 -/
theorem intervalIntegrable_one_sub_rpow_div (α : ℝ) (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    IntervalIntegrable (fun y ↦ (1 - y ^ (1 / n : ℝ)) / (α + y)) MeasureTheory.volume 0 1 := by
  have hn' : (0 : ℝ) < n := by positivity
  apply ContinuousOn.intervalIntegrable
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.div (f := fun y : ℝ ↦ 1 - y ^ (1 / n : ℝ)) (g := fun y ↦ α + y) ?_
    (by fun_prop) (by linarith [hy.1])
  exact continuousAt_const.sub (Real.continuousAt_rpow_const _ _ (Or.inr (by positivity)))

/-- lim ∫₀¹ (1 - y^(1/n))/(α + y) dy = 0。 -/
theorem tendsto_integral_one_sub_rpow_div (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ ∫ y in (0 : ℝ)..1, (1 - y ^ (1 / n : ℝ)) / (α + y)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_div_succ_mul 1 α hα) ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    exact intervalIntegral.integral_nonneg zero_le_one
      fun y hy ↦ (one_sub_rpow_div_bounds α hα hn hy).1
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have : (1 : ℝ) / ((n + 1) * α) = 1 / α - n / ((n + 1) * α) := by
      field_simp
      ring
    rw [this, ← integral_one_sub_rpow_div α n hn]
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_one_sub_rpow_div α hα hn) ?_
      fun y hy ↦ (one_sub_rpow_div_bounds α hα hn hy).2
    have hr : -1 < (1 / n : ℝ) := by
      have : (0 : ℝ) ≤ 1 / n := by positivity
      linarith
    exact (intervalIntegrable_const.sub
      (intervalIntegral.intervalIntegrable_rpow' hr)).div_const α

/-- n ≥ 1 のとき，
∫₀¹ y^(1/n)/(α(α + y)) dy = (1/α)(log((α + 1)/α) - ∫₀¹ (1 - y^(1/n))/(α + y) dy)。 -/
theorem integral_rpow_div_eq (α : ℝ) (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    ∫ y in (0 : ℝ)..1, y ^ (1 / n : ℝ) / (α * (α + y)) =
      1 / α * (log ((α + 1) / α) - ∫ y in (0 : ℝ)..1, (1 - y ^ (1 / n : ℝ)) / (α + y)) := by
  have hi : IntervalIntegrable (fun y : ℝ ↦ 1 / (α + y)) MeasureTheory.volume 0 1 := by
    simpa using intervalIntegrable_one_div_add_pow α hα 1
  rw [← integral_one_div_add α hα, ← intervalIntegral.integral_sub hi
    (intervalIntegrable_one_sub_rpow_div α hα hn), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [← div_div]
  ring

/-- (4) α > 0 のとき，β = 1/α（(3) の答えを代入）として，
lim_{n→∞} n(β - Iₙ) = (1/α) log((α + 1)/α)。 -/
theorem part4 (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ n * (1 / α - I α n)) atTop (𝓝 (1 / α * log ((α + 1) / α))) := by
  have h := (tendsto_const_nhds (x := log ((α + 1) / α))).sub
    (tendsto_integral_one_sub_rpow_div α hα) |>.const_mul (1 / α)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [mul_sub_I_eq α hα n, integral_subst α hα hn, integral_rpow_div_eq α hα hn]

namespace Alt.DominatedConvergence

open MeasureTheory

/-- ほとんどすべての x で x ≠ 1（1点の測度は 0）。 -/
theorem ae_ne_one : ∀ᵐ x : ℝ, x ≠ 1 := by
  simpa using measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := (1 : ℝ)))

/-- 0 < x < 1 で xⁿ → 0 なので，ほとんどすべての x ∈ (0, 1] で log(α + xⁿ) → log α。 -/
theorem tendsto_log_add_pow (α : ℝ) (hα : 0 < α) : ∀ᵐ x : ℝ, x ∈ Set.uIoc 0 1 →
    Tendsto (fun n : ℕ ↦ log (α + x ^ n)) atTop (𝓝 (log α)) := by
  filter_upwards [ae_ne_one] with x hx1 hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le (lt_of_le_of_ne hx.2 hx1)
  simpa using (tendsto_const_nhds (x := α)).add h |>.log (by simpa using hα.ne')

/-- 0 ≤ x ≤ 1 で |log(α + xⁿ)| ≤ |log α| + |log(α + 1)|（log α ≤ log(α + xⁿ) ≤ log(α + 1)）。 -/
theorem abs_log_add_pow_le (α : ℝ) (hα : 0 < α) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |log (α + x ^ n)| ≤ |log α| + |log (α + 1)| := by
  have h0 := pow_nonneg hx.1 n
  have h1 := pow_le_one₀ hx.1 hx.2 (n := n)
  have hlo : log α ≤ log (α + x ^ n) := log_le_log hα (by linarith)
  have hup : log (α + x ^ n) ≤ log (α + 1) := log_le_log (by positivity) (by linarith)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (log α), le_abs_self (log (α + 1)), abs_nonneg (log α),
    abs_nonneg (log (α + 1))]

/-- (2) 別解（優収束定理）：α > 0 のとき，lim_{n→∞} ∫₀¹ log(α + xⁿ) dx = log α。 -/
theorem part2 (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, log (α + x ^ n)) atTop (𝓝 (log α)) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun (n : ℕ) x ↦ log (α + x ^ n)) (f := fun _ ↦ log α) (a := 0) (b := 1)
    (μ := volume) (l := atTop) (fun _ ↦ |log α| + |log (α + 1)|)
    (Eventually.of_forall fun n ↦
      (intervalIntegrable_iff.1 (intervalIntegrable_log_add_pow α hα n)).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun x hx ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hx
      exact abs_log_add_pow_le α hα n (Set.Ioc_subset_Icc_self hx))
    intervalIntegrable_const (tendsto_log_add_pow α hα)
  simpa using h

/-- 0 < x < 1 で xⁿ → 0 なので，ほとんどすべての x ∈ (0, 1] で 1/(α + xⁿ) → 1/α。 -/
theorem tendsto_one_div_add_pow (α : ℝ) (hα : 0 < α) : ∀ᵐ x : ℝ, x ∈ Set.uIoc 0 1 →
    Tendsto (fun n : ℕ ↦ 1 / (α + x ^ n)) atTop (𝓝 (1 / α)) := by
  filter_upwards [ae_ne_one] with x hx1 hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le (lt_of_le_of_ne hx.2 hx1)
  simpa using ((tendsto_const_nhds (x := α)).add h).inv₀ (by simpa using hα.ne')

/-- (3) 別解（優収束定理）：α > 0 のとき，lim_{n→∞} Iₙ = 1/α。 -/
theorem part3 (α : ℝ) (hα : 0 < α) : Tendsto (fun n ↦ I α n) atTop (𝓝 (1 / α)) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun (n : ℕ) x ↦ 1 / (α + x ^ n)) (f := fun _ ↦ 1 / α) (a := 0) (b := 1)
    (μ := volume) (l := atTop) (fun _ ↦ 1 / α)
    (Eventually.of_forall fun n ↦
      (intervalIntegrable_iff.1 (intervalIntegrable_one_div_add_pow α hα n)).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun x hx ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hx
      have h := part1_1 α hα _ (pow_nonneg hx.1.le n)
      have : 0 < α + x ^ n := by have := pow_nonneg hx.1.le n; positivity
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact h.2)
    intervalIntegrable_const (tendsto_one_div_add_pow α hα)
  simpa [I] using h

/-- y > 0 のとき，1/n → 0 なので y^(1/n) → 1，よって
ほとんどすべての y ∈ (0, 1] で y^(1/n)/(α(α + y)) → 1/(α(α + y))。 -/
theorem tendsto_rpow_div (α : ℝ) : ∀ᵐ y : ℝ, y ∈ Set.uIoc 0 1 →
    Tendsto (fun n : ℕ ↦ y ^ (1 / n : ℝ) / (α * (α + y))) atTop (𝓝 (1 / (α * (α + y)))) :=
  ae_of_all _ fun y hy ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hy
    have h : Tendsto (fun n : ℕ ↦ (1 / n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ ↦ y ^ (1 / n : ℝ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using ((Real.continuousAt_const_rpow hy.1.ne').tendsto).comp h
    exact h1.div_const _

/-- n ≥ 1，0 ≤ y ≤ 1 で |y^(1/n)/(α(α + y))| ≤ 1/α²。 -/
theorem abs_rpow_div_le (α : ℝ) (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y ^ (1 / n : ℝ) / (α * (α + y))| ≤ 1 / α ^ 2 := by
  have hn' : (0 : ℝ) < n := by positivity
  have h0 : 0 ≤ y ^ (1 / n : ℝ) := rpow_nonneg hy.1 _
  have h1 : y ^ (1 / n : ℝ) ≤ 1 := rpow_le_one hy.1 hy.2 (by positivity)
  have hay : 0 < α + y := by linarith [hy.1]
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hy.1]

/-- (4) 別解（優収束定理）：α > 0 のとき，β = 1/α（(3) の答えを代入）として，
lim_{n→∞} n(β - Iₙ) = (1/α) log((α + 1)/α)。 -/
theorem part4 (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ n * (1 / α - I α n)) atTop (𝓝 (1 / α * log ((α + 1) / α))) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun (n : ℕ) y ↦ y ^ (1 / n : ℝ) / (α * (α + y))) (f := fun y ↦ 1 / (α * (α + y)))
    (a := 0) (b := 1) (μ := volume) (l := atTop) (fun _ ↦ 1 / α ^ 2)
    (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by positivity
      refine ContinuousOn.aestronglyMeasurable (fun y hy ↦ ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le zero_le_one] at hy
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.div (f := fun y : ℝ ↦ y ^ (1 / n : ℝ)) (g := fun y ↦ α * (α + y)) ?_
        (by fun_prop) (by have := hy.1; positivity)
      exact Real.continuousAt_rpow_const _ _ (Or.inr (by positivity)))
    (by
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact ae_of_all _ fun y hy ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hy
        exact abs_rpow_div_le α hα hn (Set.Ioc_subset_Icc_self hy))
    intervalIntegrable_const (tendsto_rpow_div α)
  have hlim : ∫ y in (0 : ℝ)..1, 1 / (α * (α + y)) = 1 / α * log ((α + 1) / α) := by
    rw [← integral_one_div_add α hα, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [one_div_mul_one_div]
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [mul_sub_I_eq α hα n, integral_subst α hα hn]

end Alt.DominatedConvergence

namespace Alt.IntegrationByParts

/-- x ≥ 0 のとき，{log(α + xⁿ)}' = nxⁿ⁻¹/(α + xⁿ)。 -/
theorem hasDerivAt_log_add_pow (α : ℝ) (hα : 0 < α) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x ↦ log (α + x ^ n)) (n * x ^ (n - 1) / (α + x ^ n)) x :=
  ((hasDerivAt_pow n x).const_add α).log (by positivity)

/-- 部分積分により，
∫₀¹ x·{nxⁿ⁻¹/(α + xⁿ)} dx = ∫₀¹ x·{log(α + xⁿ)}' dx = log(α + 1) - ∫₀¹ log(α + xⁿ) dx。 -/
theorem integral_mul_deriv_log (α : ℝ) (hα : 0 < α) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x * (n * x ^ (n - 1) / (α + x ^ n)) =
      log (α + 1) - ∫ x in (0 : ℝ)..1, log (α + x ^ n) := by
  have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 0 < α + x ^ n := fun x hx ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have := pow_nonneg hx.1 n
    positivity
  have hint : IntervalIntegrable (fun x : ℝ ↦ n * x ^ (n - 1) / (α + x ^ n))
      MeasureTheory.volume 0 1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ (hpos x hx).ne').intervalIntegrable
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x ↦ x) (u' := fun _ ↦ 1) (v := fun x ↦ log (α + x ^ n))
    (fun x _ ↦ hasDerivAt_id' x)
    (fun x hx ↦ hasDerivAt_log_add_pow α hα n (by
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact hx.1))
    intervalIntegrable_const hint
  simpa using h

/-- n ≥ 1 のとき，n(1/α - Iₙ) = (1/α)∫₀¹ x·{nxⁿ⁻¹/(α + xⁿ)} dx
= (1/α){log(α + 1) - ∫₀¹ log(α + xⁿ) dx}。 -/
theorem mul_sub_I_eq_log_sub (α : ℝ) (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    n * (1 / α - I α n) =
      1 / α * (log (α + 1) - ∫ x in (0 : ℝ)..1, log (α + x ^ n)) := by
  rw [mul_sub_I_eq α hα n, ← integral_mul_deriv_log α hα n,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← mul_pow_sub_one hn x, ← div_div]
  ring

/-- (4) 別解（部分積分）：α > 0 のとき，β = 1/α（(3) の答えを代入）として，(2) より
n(β - Iₙ) = (1/α){log(α + 1) - ∫₀¹ log(α + xⁿ) dx} → (1/α){log(α + 1) - log α}，つまり
lim_{n→∞} n(β - Iₙ) = (1/α) log((α + 1)/α)。 -/
theorem part4 (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ n * (1 / α - I α n)) atTop (𝓝 (1 / α * log ((α + 1) / α))) := by
  rw [log_div (by positivity) hα.ne']
  refine (((part2 α hα).const_sub (log (α + 1))).const_mul (1 / α)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (mul_sub_I_eq_log_sub α hα hn).symm

end Alt.IntegrationByParts

end NyushiMath.YNU.Y2026.LateScience.Problem05
