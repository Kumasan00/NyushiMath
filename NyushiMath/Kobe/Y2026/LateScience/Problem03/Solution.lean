module

public import Mathlib

/-!
# 神戸大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem03

open Real Filter Topology

/-- log₂(7^{1/x}) = (1/x) log₂ 7。 -/
theorem logb_rpow_seven (x : ℝ) : logb 2 ((7 : ℝ) ^ (1 / x)) = 1 / x * logb 2 7 :=
  logb_rpow_eq_mul_logb_of_pos (by norm_num)

/-- 4^{log₂ 7} = 2^{2 log₂ 7} = 2^{log₂ 49} = 49。 -/
theorem four_rpow_logb_seven : (4 : ℝ) ^ logb 2 7 = 49 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num),
    show (2 : ℝ) * logb 2 7 = logb 2 49 by
      rw [show (49 : ℝ) = 7 ^ 2 by norm_num, logb_pow]; push_cast; ring,
    rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-- (1) x > 0 のとき，(4^x)^{log₂(7^{1/x})} = 49。 -/
theorem part1 (x : ℝ) (hx : 0 < x) :
    ((4 : ℝ) ^ x) ^ logb 2 ((7 : ℝ) ^ (1 / x)) = 49 := by
  rw [logb_rpow_seven, ← rpow_mul (by norm_num), show x * (1 / x * logb 2 7) = logb 2 7 by
    field_simp [hx.ne'], four_rpow_logb_seven]

/-- 関数 f(x) = x^{log(2^{log x})}（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := x ^ log ((2 : ℝ) ^ log x)

/-- x > 0 のとき f(x) > 0。 -/
theorem f_pos {x : ℝ} (hx : 0 < x) : 0 < f x := rpow_pos_of_pos hx _

/-- x > 0 のとき log f(x) = log 2 · (log x)²。 -/
theorem log_f {x : ℝ} (hx : 0 < x) : log (f x) = log 2 * log x ^ 2 := by
  rw [f, log_rpow hx, log_rpow two_pos]
  ring

/-- x > 0 のとき f(x) = e^{log 2 · (log x)²}。 -/
theorem f_eq_exp {x : ℝ} (hx : 0 < x) : f x = exp (log 2 * log x ^ 2) := by
  rw [← log_f hx, exp_log (f_pos hx)]

/-- x > 0 のとき f'(x) = (2 log 2 · f(x) / x) · log x（log f(x) の両辺を微分する）。 -/
theorem hasDerivAt_f {x : ℝ} (hx : 0 < x) :
    HasDerivAt f (2 * log 2 * f x / x * log x) x := by
  have h : HasDerivAt (fun y ↦ exp (log 2 * log y ^ 2))
      (exp (log 2 * log x ^ 2) * (log 2 * (2 * log x * x⁻¹))) x := by
    have := ((hasDerivAt_log hx.ne').pow 2).const_mul (log 2) |>.exp
    simpa using this
  have heq : f =ᶠ[𝓝 x] fun y ↦ exp (log 2 * log y ^ 2) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ f_eq_exp hy
  convert h.congr_of_eventuallyEq heq using 1
  rw [f_eq_exp hx]
  field_simp

/-- f は x > 0 で連続。 -/
theorem continuousOn_f : ContinuousOn f (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_f hx).continuousAt.continuousWithinAt

/-- f(1) = 1^{log 1 · log 2} = 1。 -/
theorem f_one : f 1 = 1 := by
  simp [f]

/-- x → +0 で log f(x) = log 2 · (log x)² → ∞。 -/
theorem tendsto_log_f_nhdsGT : Tendsto (fun x ↦ log (f x)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun x ↦ log 2 * log x ^ 2) (𝓝[>] 0) atTop := by
    refine Tendsto.const_mul_atTop (log_pos one_lt_two) ?_
    have := (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
    exact this.congr fun x ↦ by simp
  exact h.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ (log_f hx).symm)

/-- x → ∞ で log f(x) = log 2 · (log x)² → ∞。 -/
theorem tendsto_log_f_atTop : Tendsto (fun x ↦ log (f x)) atTop atTop := by
  have h : Tendsto (fun x ↦ log 2 * log x ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop).const_mul_atTop
      (log_pos one_lt_two)
  exact h.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ (log_f hx).symm)

/-- x → +0 で f(x) → ∞。 -/
theorem tendsto_f_nhdsGT : Tendsto f (𝓝[>] 0) atTop :=
  (tendsto_exp_atTop.comp tendsto_log_f_nhdsGT).congr'
    (eventually_mem_nhdsWithin.mono fun _ hx ↦ exp_log (f_pos hx))

/-- x → ∞ で f(x) → ∞。 -/
theorem tendsto_f_atTop : Tendsto f atTop atTop :=
  (tendsto_exp_atTop.comp tendsto_log_f_atTop).congr'
    ((eventually_gt_atTop 0).mono fun _ hx ↦ exp_log (f_pos hx))

/-- (2) x → +0 で f(x) → ∞，x → ∞ で f(x) → ∞。
f は 0 < x ≤ 1 で減少，x ≥ 1 で増加し，x = 1 で最小値 1 をとる。 -/
theorem part2 :
    Tendsto f (𝓝[>] 0) atTop ∧ Tendsto f atTop atTop ∧
      StrictAntiOn f (Set.Ioc 0 1) ∧ StrictMonoOn f (Set.Ici 1) ∧
      IsLeast (f '' Set.Ioi 0) 1 ∧ f 1 = 1 := by
  have hanti : StrictAntiOn f (Set.Ioc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
      (continuousOn_f.mono fun x hx ↦ hx.1) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_f hx.1).deriv]
    exact mul_neg_of_pos_of_neg
      (div_pos (mul_pos (mul_pos two_pos (log_pos one_lt_two)) (f_pos hx.1)) hx.1)
      (log_neg hx.1 hx.2)
  have hmono : StrictMonoOn f (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (continuousOn_f.mono fun x (hx : 1 ≤ x) ↦ zero_lt_one.trans_le hx) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [(hasDerivAt_f hx0).deriv]
    exact mul_pos (div_pos (mul_pos (mul_pos two_pos (log_pos one_lt_two)) (f_pos hx0)) hx0)
      (log_pos hx)
  refine ⟨tendsto_f_nhdsGT, tendsto_f_atTop, hanti, hmono, ⟨⟨1, one_pos, f_one⟩, ?_⟩, f_one⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← f_one]
  rcases le_total x 1 with h | h
  · exact hanti.antitoneOn ⟨hx, h⟩ ⟨one_pos, le_rfl⟩ h
  · exact hmono.monotoneOn le_rfl h h

namespace Alt.Composition

/-- (log x)² は 0 < x ≤ 1 で減少（log x は増加して 0 以下）。 -/
theorem strictAntiOn_log_sq : StrictAntiOn (fun x ↦ log x ^ 2) (Set.Ioc 0 1) := by
  intro a ha b hb hab
  have h₁ : log a < log b := log_lt_log ha.1 hab
  have h₂ : log b ≤ 0 := log_nonpos hb.1.le hb.2
  dsimp only
  nlinarith

/-- (log x)² は x ≥ 1 で増加（log x は増加して 0 以上）。 -/
theorem strictMonoOn_log_sq : StrictMonoOn (fun x ↦ log x ^ 2) (Set.Ici 1) := by
  intro a (ha : 1 ≤ a) b _ hab
  have h₁ : log a < log b := log_lt_log (zero_lt_one.trans_le ha) hab
  have h₂ : 0 ≤ log a := log_nonneg ha
  dsimp only
  nlinarith

/-- x > 0 のとき f(x) = e^{log 2 · (log x)²} ≥ e⁰ = 1。 -/
theorem one_le_f {x : ℝ} (hx : 0 < x) : 1 ≤ f x := by
  rw [f_eq_exp hx]
  exact one_le_exp (mul_nonneg (log_nonneg one_le_two) (sq_nonneg _))

/-- (2) 別解（合成関数の単調性）：x → +0 で f(x) → ∞，x → ∞ で f(x) → ∞。
f は 0 < x ≤ 1 で減少，x ≥ 1 で増加し，x = 1 で最小値 1 をとる。 -/
theorem part2 :
    Tendsto f (𝓝[>] 0) atTop ∧ Tendsto f atTop atTop ∧
      StrictAntiOn f (Set.Ioc 0 1) ∧ StrictMonoOn f (Set.Ici 1) ∧
      IsLeast (f '' Set.Ioi 0) 1 ∧ f 1 = 1 := by
  have hc : StrictMono fun t ↦ exp (log 2 * t) :=
    exp_strictMono.comp (strictMono_mul_left_of_pos (log_pos one_lt_two))
  refine ⟨tendsto_f_nhdsGT, tendsto_f_atTop, ?_, ?_,
    ⟨⟨1, one_pos, f_one⟩, ?_⟩, f_one⟩
  · intro a ha b hb hab
    rw [f_eq_exp ha.1, f_eq_exp hb.1]
    exact hc (strictAntiOn_log_sq ha hb hab)
  · intro a (ha : 1 ≤ a) b (hb : 1 ≤ b) hab
    rw [f_eq_exp (zero_lt_one.trans_le ha), f_eq_exp (zero_lt_one.trans_le hb)]
    exact hc (strictMonoOn_log_sq ha hb hab)
  · rintro _ ⟨x, hx, rfl⟩
    exact one_le_f hx

end Alt.Composition

end NyushiMath.Kobe.Y2026.LateScience.Problem03
