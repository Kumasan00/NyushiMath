module

public import Mathlib

/-!
# 北海道大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.LateScience.Problem01

/-- 関数 f(x) = 2x + 8/x²（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 2 * x + 8 / x ^ 2

/-- 関数 g(x) = x²/2 + 8/x（x > 0 で考える）。 -/
noncomputable def g (x : ℝ) : ℝ := x ^ 2 / 2 + 8 / x

/-- x > 0 のとき，f(x) - g(x) = -(x - 2)³(x + 2)/(2x²)。 -/
theorem f_sub_g {x : ℝ} (hx : 0 < x) :
    f x - g x = -((x - 2) ^ 3 * (x + 2)) / (2 * x ^ 2) := by
  unfold f g
  field_simp
  ring

/-- x > 0 のとき，f(x) - g(x) ≥ 0 となるのは x ≤ 2 のときに限る（-(x + 2)/(2x²) < 0 より
(x - 2)³ ≤ 0 と同値）。 -/
theorem f_sub_g_nonneg_iff {x : ℝ} (hx : 0 < x) : 0 ≤ f x - g x ↔ x ≤ 2 := by
  rw [f_sub_g hx, le_div_iff₀ (by positivity), zero_mul, neg_nonneg,
    show (x - 2) ^ 3 * (x + 2) ≤ 0 ↔ (x - 2) ^ 3 ≤ 0 by
      simpa using mul_le_mul_iff_of_pos_right (b := (x - 2) ^ 3) (c := 0)
        (by linarith : (0 : ℝ) < x + 2),
    Odd.pow_nonpos_iff (by decide), sub_nonpos]

/-- (1) x > 0 で f(x) ≥ g(x) となる x の範囲は 0 < x ≤ 2。 -/
theorem part1 (x : ℝ) : (0 < x ∧ g x ≤ f x) ↔ x ∈ Set.Ioc 0 2 := by
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, (f_sub_g_nonneg_iff hx).1 (sub_nonneg.2 h)⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, sub_nonneg.1 ((f_sub_g_nonneg_iff hx).2 h)⟩

/-- x > 0 で，F(x) = x² - 8/x - x³/6 - 8 log x は f(x) - g(x) の原始関数。 -/
theorem hasDerivAt_antideriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ x ^ 2 - 8 / x - x ^ 3 / 6 - 8 * Real.log x) (f x - g x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h := ((((hasDerivAt_pow 2 x).sub ((hasDerivAt_inv hx0).const_mul 8)).sub
    ((hasDerivAt_pow 3 x).div_const 6)).sub ((Real.hasDerivAt_log hx0).const_mul 8))
  convert h using 1
  · funext y
    simp [div_eq_mul_inv]
  · unfold f g
    field_simp
    ring

/-- 0 < a，0 < b のとき，∫_a^b (f(x) - g(x)) dx = F(b) - F(a)。 -/
theorem integral_f_sub_g {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, (f x - g x) =
      (b ^ 2 - 8 / b - b ^ 3 / 6 - 8 * Real.log b) -
        (a ^ 2 - 8 / a - a ^ 3 / 6 - 8 * Real.log a) := by
  have hpos : ∀ x ∈ Set.uIcc a b, 0 < x := fun x hx ↦
    lt_of_lt_of_le (lt_min ha hb) hx.1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_antideriv (hpos x hx)) ?_
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  have hx0 : x ≠ 0 := (hpos x hx).ne'
  unfold f g
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

/-- (1) より，|f(x) - g(x)| は 1 ≤ x ≤ 2 で f(x) - g(x)，2 ≤ x ≤ 4 で -(f(x) - g(x)) なので，
∫_1^4 |f(x) - g(x)| dx = ∫_1^2 (f(x) - g(x)) dx - ∫_2^4 (f(x) - g(x)) dx。 -/
theorem integral_abs_eq :
    ∫ x in (1 : ℝ)..4, |f x - g x| =
      (∫ x in (1 : ℝ)..2, (f x - g x)) - ∫ x in (2 : ℝ)..4, (f x - g x) := by
  have hc : ContinuousOn (fun x ↦ f x - g x) (Set.Icc 1 4) := fun x hx ↦ by
    have hx0 : x ≠ 0 := by linarith [hx.1]
    unfold f g
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hi : ∀ a b, a ∈ Set.Icc (1 : ℝ) 4 → b ∈ Set.Icc (1 : ℝ) 4 →
      IntervalIntegrable (fun x ↦ |f x - g x|) MeasureTheory.volume a b := fun a b ha hb ↦
    ((hc.mono (Set.uIcc_subset_Icc ha hb)).abs).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi 1 2 (by norm_num) (by norm_num)) (hi 2 4 (by norm_num) (by norm_num)),
    sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact abs_of_nonneg ((f_sub_g_nonneg_iff (by linarith [hx.1])).2 hx.2)
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    refine abs_of_nonpos ?_
    rw [f_sub_g (by linarith [hx.1])]
    have : 0 ≤ (x - 2) ^ 3 * (x + 2) := mul_nonneg (pow_nonneg (by linarith [hx.1]) 3)
      (by linarith [hx.1])
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 this) (by positivity)

/-- (2) ∫₁⁴ |f(x) - g(x)| dx = 7/6。 -/
theorem part2 : ∫ x in (1 : ℝ)..4, |f x - g x| = 7 / 6 := by
  rw [integral_abs_eq, integral_f_sub_g (by norm_num) (by norm_num),
    integral_f_sub_g (by norm_num) (by norm_num), Real.log_one,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

namespace Alt.Derivative

/-- x > 0 のとき，(f - g)'(x) = -(x - 2)²(x² + 2x + 4)/x³。 -/
theorem hasDerivAt_f_sub_g {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ f x - g x) (-((x - 2) ^ 2 * (x ^ 2 + 2 * x + 4)) / x ^ 3) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have h := ((((hasDerivAt_id x).const_mul 2).add
    ((hasDerivAt_zpow (-2) x (Or.inl hx0)).const_mul 8)).sub
    (((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_inv hx0).const_mul 8)))
  convert h using 1
  · funext y
    unfold f g
    simp [div_eq_mul_inv, zpow_neg]
  · field_simp
    norm_num [zpow_neg, zpow_ofNat]
    field_simp
    ring

/-- f - g は x > 0 で連続。 -/
theorem continuousOn_f_sub_g : ContinuousOn (fun x ↦ f x - g x) (Set.Ioi 0) := fun _ hx ↦
  (hasDerivAt_f_sub_g hx).continuousAt.continuousWithinAt

/-- 0 < x < 2，x > 2 で (f - g)'(x) < 0。 -/
theorem deriv_f_sub_g_neg {x : ℝ} (hx : 0 < x) (h2 : x ≠ 2) :
    deriv (fun x ↦ f x - g x) x < 0 := by
  rw [(hasDerivAt_f_sub_g hx).deriv, neg_div, neg_lt_zero]
  have : x - 2 ≠ 0 := sub_ne_zero.2 h2
  positivity

/-- f - g は 0 < x ≤ 2 で狭義単調減少。 -/
theorem strictAntiOn_Ioc : StrictAntiOn (fun x ↦ f x - g x) (Set.Ioc 0 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 2)
    (continuousOn_f_sub_g.mono Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  exact deriv_f_sub_g_neg hx.1 hx.2.ne

/-- f - g は x ≥ 2 で狭義単調減少。 -/
theorem strictAntiOn_Ici : StrictAntiOn (fun x ↦ f x - g x) (Set.Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 2)
    (continuousOn_f_sub_g.mono fun _ hx ↦ lt_of_lt_of_le two_pos hx) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_f_sub_g_neg (by linarith [hx.out]) hx.out.ne'

/-- f(2) - g(2) = 0。 -/
theorem f_sub_g_two : f 2 - g 2 = 0 := by
  norm_num [f, g]

/-- (1) 別解（微分による増減）：x > 0 で f(x) ≥ g(x) となる x の範囲は 0 < x ≤ 2。 -/
theorem part1 (x : ℝ) : (0 < x ∧ g x ≤ f x) ↔ x ∈ Set.Ioc 0 2 := by
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, le_of_not_gt fun h2 ↦ ?_⟩
    have := strictAntiOn_Ici (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h2.le) h2
    simp only [f_sub_g_two] at this
    linarith
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    have := strictAntiOn_Ioc.antitoneOn ⟨hx, h⟩ ⟨two_pos, le_rfl⟩ h
    simp only [f_sub_g_two] at this
    linarith

end Alt.Derivative

end NyushiMath.Hokkaido.Y2026.LateScience.Problem01
