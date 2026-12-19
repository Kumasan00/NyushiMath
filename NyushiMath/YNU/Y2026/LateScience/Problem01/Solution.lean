module

public import Mathlib
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RiemannSum

/-!
# 横浜国立大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem01

open Filter Topology Real

/-- 関数 f(x) = ((x + 1)eˣ - 3x + 1)/(eˣ - 3)（x ≠ log 3 で定義。分母 eˣ - 3 は x = log 3 で 0）。 -/
noncomputable def f (x : ℝ) : ℝ := ((x + 1) * exp x - 3 * x + 1) / (exp x - 3)

/-- 0 < log 3。 -/
theorem log_three_pos : 0 < log 3 := log_pos (by norm_num)

/-- log 3 < log 9。 -/
theorem log_three_lt_log_nine : log 3 < log 9 := log_lt_log (by norm_num) (by norm_num)

/-- x ≠ log 3 なら分母は eˣ - 3 ≠ 0。 -/
theorem exp_sub_three_ne_zero {x : ℝ} (hx : x ≠ log 3) : exp x - 3 ≠ 0 := by
  intro h
  apply hx
  rw [← show exp x = 3 by linarith, log_exp]

/-- 商の微分により f'(x) = (eˣ - 1)(eˣ - 9)/(eˣ - 3)²（x ≠ log 3）。 -/
theorem hasDerivAt_f {x : ℝ} (hx : x ≠ log 3) :
    HasDerivAt f ((exp x - 1) * (exp x - 9) / (exp x - 3) ^ 2) x := by
  have hD := exp_sub_three_ne_zero hx
  have hN : HasDerivAt (fun y ↦ (y + 1) * exp y - 3 * y + 1)
      (1 * exp x + (x + 1) * exp x - 3 * 1) x :=
    ((((hasDerivAt_id x).add_const 1).mul (hasDerivAt_exp x)).sub
      ((hasDerivAt_id x).const_mul 3)).add_const 1
  refine (hN.div ((hasDerivAt_exp x).sub_const 3) hD).congr_deriv ?_
  field_simp
  ring

/-- log 3 を含まない集合の上で f は連続。 -/
theorem continuousOn_f {s : Set ℝ} (hs : log 3 ∉ s) : ContinuousOn f s :=
  fun _ hx ↦ (hasDerivAt_f fun h ↦ hs (h ▸ hx)).continuousAt.continuousWithinAt

/-- f' の符号：x < 0 なら eˣ < 1 < 9 だから f'(x) > 0。 -/
theorem deriv_f_pos_of_neg {x : ℝ} (hx : x < 0) : 0 < deriv f x := by
  have hx3 : x ≠ log 3 := by linarith [log_three_pos]
  have h1 : exp x < 1 := exp_lt_one_iff.mpr hx
  rw [(hasDerivAt_f hx3).deriv]
  exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    (pow_two_pos_of_ne_zero (exp_sub_three_ne_zero hx3))

/-- f' の符号：x > log 9 なら eˣ > 9 > 1 だから f'(x) > 0。 -/
theorem deriv_f_pos_of_gt {x : ℝ} (hx : log 9 < x) : 0 < deriv f x := by
  have hx3 : x ≠ log 3 := by linarith [log_three_lt_log_nine]
  have h9 : 9 < exp x := (log_lt_iff_lt_exp (by norm_num)).mp hx
  rw [(hasDerivAt_f hx3).deriv]
  exact div_pos (mul_pos (by linarith) (by linarith))
    (pow_two_pos_of_ne_zero (exp_sub_three_ne_zero hx3))

/-- f' の符号：0 < x < log 9，x ≠ log 3 なら 1 < eˣ < 9 だから f'(x) < 0。 -/
theorem deriv_f_neg {x : ℝ} (hx : x ∈ Set.Ioo 0 (log 9)) (hx3 : x ≠ log 3) : deriv f x < 0 := by
  have h1 : 1 < exp x := one_lt_exp_iff.mpr hx.1
  have h9 : exp x < 9 := (lt_log_iff_exp_lt (by norm_num)).mp hx.2
  rw [(hasDerivAt_f hx3).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    (pow_two_pos_of_ne_zero (exp_sub_three_ne_zero hx3))

/-- f は x ≤ 0 で増加。 -/
theorem strictMonoOn_Iic : StrictMonoOn f (Set.Iic 0) :=
  strictMonoOn_of_deriv_pos (convex_Iic 0)
    (continuousOn_f fun h ↦ absurd (Set.mem_Iic.mp h) (not_le.mpr log_three_pos)) fun x hx ↦ by
    rw [interior_Iic] at hx
    exact deriv_f_pos_of_neg hx

/-- f は 0 ≤ x < log 3 で減少。 -/
theorem strictAntiOn_Ico : StrictAntiOn f (Set.Ico 0 (log 3)) :=
  strictAntiOn_of_deriv_neg (convex_Ico 0 (log 3))
    (continuousOn_f fun h ↦ lt_irrefl _ h.2) fun x hx ↦ by
    rw [interior_Ico] at hx
    exact deriv_f_neg ⟨hx.1, hx.2.trans log_three_lt_log_nine⟩ hx.2.ne

/-- f は log 3 < x ≤ log 9 で減少。 -/
theorem strictAntiOn_Ioc : StrictAntiOn f (Set.Ioc (log 3) (log 9)) :=
  strictAntiOn_of_deriv_neg (convex_Ioc (log 3) (log 9))
    (continuousOn_f fun h ↦ lt_irrefl _ h.1) fun x hx ↦ by
    rw [interior_Ioc] at hx
    exact deriv_f_neg ⟨log_three_pos.trans hx.1, hx.2⟩ hx.1.ne'

/-- f は x ≥ log 9 で増加。 -/
theorem strictMonoOn_Ici : StrictMonoOn f (Set.Ici (log 9)) :=
  strictMonoOn_of_deriv_pos (convex_Ici (log 9))
    (continuousOn_f fun h ↦ absurd (Set.mem_Ici.mp h) (not_le.mpr log_three_lt_log_nine))
    fun x hx ↦ by
    rw [interior_Ici] at hx
    exact deriv_f_pos_of_gt hx

/-- f(0) = 2/(-2) = -1。 -/
theorem f_zero : f 0 = -1 := by
  norm_num [f]

/-- f(log 9) = (9(log 9 + 1) - 3 log 9 + 1)/6 = log 9 + 5/3。 -/
theorem f_log_nine : f (log 9) = log 9 + 5 / 3 := by
  rw [f, exp_log (by norm_num)]
  ring

/-- x = 0 で極大：左の区間 x ≤ 0 で増加，右の区間 0 ≤ x < log 3 で減少。 -/
theorem isLocalMax_zero : IsLocalMax f 0 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) log_three_pos] with y hy
  rcases le_total y 0 with h | h
  · exact strictMonoOn_Iic.monotoneOn h le_rfl h
  · exact strictAntiOn_Ico.antitoneOn ⟨le_rfl, log_three_pos⟩ ⟨h, hy.2⟩ h

/-- x = log 9 で極小：左の区間 log 3 < x ≤ log 9 で減少，右の区間 x ≥ log 9 で増加。 -/
theorem isLocalMin_log_nine : IsLocalMin f (log 9) := by
  filter_upwards [Ioo_mem_nhds log_three_lt_log_nine (lt_add_one (log 9))] with y hy
  rcases le_total y (log 9) with h | h
  · exact strictAntiOn_Ioc.antitoneOn ⟨hy.1, h⟩ ⟨log_three_lt_log_nine, le_rfl⟩ h
  · exact strictMonoOn_Ici.monotoneOn le_rfl h h

/-- x = 0 は極小でない：左側の区間 x ≤ 0 で増加する。 -/
theorem not_isLocalMin_zero : ¬IsLocalMin f 0 := by
  refine NyushiMath.not_isLocalMin_of_left ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact strictMonoOn_Iic (Set.mem_Iic.mpr (le_of_lt hy)) le_rfl hy

/-- x = log 9 は極大でない：右側の区間 x ≥ log 9 で増加する。 -/
theorem not_isLocalMax_log_nine : ¬IsLocalMax f (log 9) := by
  refine NyushiMath.not_isLocalMax_of_right ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact strictMonoOn_Ici le_rfl (Set.mem_Ici.mpr (le_of_lt hy)) hy

/-- 極大となるのは x = 0 だけ（増減表より）。 -/
theorem localMax_set : {x | x ≠ log 3 ∧ IsLocalMax f x} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx3, hm⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn (a := x - 1) ⟨by linarith, h⟩
        (strictMonoOn_Iic.mono Set.Icc_subset_Iic_self) hm
    rcases lt_or_gt_of_ne hx3 with h3 | h3
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn (b := (x + log 3) / 2) ⟨h, by linarith⟩
        (strictAntiOn_Ico.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) hm
    rcases lt_trichotomy x (log 9) with h9 | rfl | h9
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn (a := (log 3 + x) / 2) ⟨by linarith, h9⟩
        (strictAntiOn_Ioc.mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩) hm
    · exact not_isLocalMax_log_nine hm
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn (b := x + 1) ⟨h9, by linarith⟩
        (strictMonoOn_Ici.mono Set.Icc_subset_Ici_self) hm
  · rintro rfl
    exact ⟨log_three_pos.ne, isLocalMax_zero⟩

/-- 極小となるのは x = log 9 だけ（増減表より）。 -/
theorem localMin_set : {x | x ≠ log 3 ∧ IsLocalMin f x} = {log 9} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx3, hm⟩
    by_contra hne
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn (a := x - 1) ⟨by linarith, h⟩
        (strictMonoOn_Iic.mono Set.Icc_subset_Iic_self) hm
    · exact not_isLocalMin_zero hm
    rcases lt_or_gt_of_ne hx3 with h3 | h3
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn (b := (x + log 3) / 2) ⟨h, by linarith⟩
        (strictAntiOn_Ico.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩) hm
    rcases lt_or_gt_of_ne hne with h9 | h9
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn (a := (log 3 + x) / 2) ⟨by linarith, h9⟩
        (strictAntiOn_Ioc.mono fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩) hm
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn (b := x + 1) ⟨h9, by linarith⟩
        (strictMonoOn_Ici.mono Set.Icc_subset_Ici_self) hm
  · rintro rfl
    exact ⟨log_three_lt_log_nine.ne', isLocalMin_log_nine⟩

/-- x < 0 で f(x) = x · ((1 + 1/x)eˣ - 3 + 1/x)/(eˣ - 3) と書け，x → -∞ で
((1 + 1/x)eˣ - 3 + 1/x)/(eˣ - 3) → (0 - 3 + 0)/(0 - 3) = 1 だから f(x) → -∞。 -/
theorem tendsto_f_atBot : Tendsto f atBot atBot := by
  have hi : Tendsto (fun x : ℝ ↦ 1 / x) atBot (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atBot_zero
  have h1 : Tendsto (fun x : ℝ ↦ ((1 + 1 / x) * exp x - 3 + 1 / x) / (exp x - 3)) atBot
      (𝓝 1) := by
    have h : Tendsto (fun x : ℝ ↦ ((1 + 1 / x) * exp x - 3 + 1 / x) / (exp x - 3)) atBot
        (𝓝 (((1 + 0) * 0 - 3 + 0) / (0 - 3))) :=
      (((tendsto_const_nhds.add hi).mul tendsto_exp_atBot).sub_const 3 |>.add hi).div
        (tendsto_exp_atBot.sub_const 3) (by norm_num)
    rwa [show ((1 + 0) * 0 - 3 + 0) / (0 - 3 : ℝ) = 1 by norm_num] at h
  refine (tendsto_id.atBot_mul_pos one_pos h1).congr' ?_
  filter_upwards [eventually_lt_atBot 0] with x hx
  have hx0 : x ≠ 0 := hx.ne
  have hx3 : exp x - 3 ≠ 0 := by linarith [exp_lt_one_iff.mpr hx]
  rw [f, id]
  field_simp

/-- x > 0 で f(x) = x · (1 + 1/x - 3e⁻ˣ + e⁻ˣ/x)/(1 - 3e⁻ˣ) と書け，x → ∞ で
(1 + 1/x - 3e⁻ˣ + e⁻ˣ/x)/(1 - 3e⁻ˣ) → 1 だから f(x) → ∞。 -/
theorem tendsto_f_atTop : Tendsto f atTop atTop := by
  have hi : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he := tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun x : ℝ ↦ (1 + 1 / x - 3 * exp (-x) + exp (-x) / x) / (1 - 3 * exp (-x)))
      atTop (𝓝 1) := by
    have h : Tendsto
        (fun x : ℝ ↦ (1 + 1 / x - 3 * exp (-x) + exp (-x) / x) / (1 - 3 * exp (-x))) atTop
        (𝓝 ((1 + 0 - 3 * 0 + 0) / (1 - 3 * 0))) :=
      (((tendsto_const_nhds.add hi).sub (he.const_mul 3)).add (he.div_atTop tendsto_id)).div
        (tendsto_const_nhds.sub (he.const_mul 3)) (by norm_num)
    rwa [show (1 + 0 - 3 * 0 + 0) / (1 - 3 * 0 : ℝ) = 1 by norm_num] at h
  refine (tendsto_id.atTop_mul_pos one_pos h1).congr' ?_
  filter_upwards [eventually_gt_atTop (log 3)] with x hx
  have hx0 : x ≠ 0 := by linarith [log_three_pos]
  have hx3 : exp x - 3 ≠ 0 := by linarith [(log_lt_iff_lt_exp (by norm_num)).mp hx]
  rw [f, id, exp_neg]
  field_simp

/-- 分子 (x + 1)eˣ - 3x + 1 は x → log 3 で (log 3 + 1)·3 - 3 log 3 + 1 = 4 に近づく。 -/
theorem tendsto_numerator :
    Tendsto (fun x ↦ (x + 1) * exp x - 3 * x + 1) (𝓝 (log 3)) (𝓝 4) := by
  have hc : Continuous fun x ↦ (x + 1) * exp x - 3 * x + 1 := by fun_prop
  have h4 : (log 3 + 1) * exp (log 3) - 3 * log 3 + 1 = 4 := by
    rw [exp_log (by norm_num)]
    ring
  simpa only [h4] using hc.tendsto (log 3)

/-- x → log 3 - 0 で，分子 → 4 > 0，分母 eˣ - 3 → -0 だから f(x) → -∞。 -/
theorem tendsto_log_three_left : Tendsto f (𝓝[<] (log 3)) atBot := by
  have hD : Tendsto (fun x ↦ exp x - 3) (𝓝[<] (log 3)) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun x ↦ exp x - 3 := by fun_prop
      have h := (hc.tendsto (log 3)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (log 3)))
      simpa only [exp_log (by norm_num : (0 : ℝ) < 3), sub_self] using h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_neg.mpr ((lt_log_iff_exp_lt (by norm_num)).mp hx)
  have h := (tendsto_numerator.mono_left nhdsWithin_le_nhds).pos_mul_atBot (by norm_num)
    (tendsto_inv_nhdsLT_zero.comp hD)
  refine h.congr fun x ↦ ?_
  rw [Function.comp_apply, f, div_eq_mul_inv]

/-- x → log 3 + 0 で，分子 → 4 > 0，分母 eˣ - 3 → +0 だから f(x) → ∞。 -/
theorem tendsto_log_three_right : Tendsto f (𝓝[>] (log 3)) atTop := by
  have hD : Tendsto (fun x ↦ exp x - 3) (𝓝[>] (log 3)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun x ↦ exp x - 3 := by fun_prop
      have h := (hc.tendsto (log 3)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (log 3)))
      simpa only [exp_log (by norm_num : (0 : ℝ) < 3), sub_self] using h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr ((log_lt_iff_lt_exp (by norm_num)).mp hx)
  have h := (tendsto_numerator.mono_left nhdsWithin_le_nhds).pos_mul_atTop (by norm_num)
    (tendsto_inv_nhdsGT_zero.comp hD)
  refine h.congr fun x ↦ ?_
  rw [Function.comp_apply, f, div_eq_mul_inv]

/-- (1) f は x < 0 と x > log 9 で増加し，0 < x < log 3 と log 3 < x < log 9 で減少する。
定義域 x ≠ log 3 で極大となるのは x = 0 だけで極大値は -1，極小となるのは x = log 9 だけで
極小値は log 9 + 5/3。x → -∞ と x → log 3 - 0 で f(x) → -∞，x → ∞ と x → log 3 + 0 で
f(x) → ∞。 -/
theorem part1 :
    StrictMonoOn f (Set.Iio 0) ∧ StrictMonoOn f (Set.Ioi (log 9)) ∧
      StrictAntiOn f (Set.Ioo 0 (log 3)) ∧ StrictAntiOn f (Set.Ioo (log 3) (log 9)) ∧
      {x | x ≠ log 3 ∧ IsLocalMax f x} = {0} ∧ f 0 = -1 ∧
      {x | x ≠ log 3 ∧ IsLocalMin f x} = {log 9} ∧ f (log 9) = log 9 + 5 / 3 ∧
      Tendsto f atBot atBot ∧ Tendsto f (𝓝[<] (log 3)) atBot ∧
      Tendsto f atTop atTop ∧ Tendsto f (𝓝[>] (log 3)) atTop := by
  exact ⟨strictMonoOn_Iic.mono Set.Iio_subset_Iic_self,
    strictMonoOn_Ici.mono Set.Ioi_subset_Ici_self, strictAntiOn_Ico.mono Set.Ioo_subset_Ico_self,
    strictAntiOn_Ioc.mono Set.Ioo_subset_Ioc_self,
    localMax_set, f_zero, localMin_set, f_log_nine, tendsto_f_atBot, tendsto_log_three_left,
    tendsto_f_atTop, tendsto_log_three_right⟩

/-- 和の各項の書き換え：n > 0，n + c ≠ 0 のとき
√((2k + n)/n) · k/(n(n + c)) = n/(n + c) · (1/n) · (k/n)√(2(k/n) + 1)。 -/
theorem term_eq {n : ℕ} (hn : 0 < n) (k : ℕ) {c : ℝ} (hc : (n : ℝ) + c ≠ 0) :
    √((2 * (k : ℝ) + n) / n) * ((k : ℝ) / (n * (n + c))) =
      n / (n + c) * (1 / n * ((k : ℝ) / n * √(2 * ((k : ℝ) / n) + 1))) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [show 2 * ((k : ℝ) / n) + 1 = (2 * k + n) / n by field_simp]
  field_simp

/-- n ≥ 2 のとき，-1 ≤ sin k ≤ 1 より
(1/n) Σ_{k=1}^n √(2k/n + 1) · k/(n + 1) ≤ Σ_{k=1}^n √((2k + n)/n) · k/(n(n + sin k))。
左辺を n/(n + 1) · (1/n) Σ_{k=1}^n (k/n)√(2(k/n) + 1) の形で書く。 -/
theorem lower_le {n : ℕ} (hn : 2 ≤ n) :
    n / (n + 1) * (1 / n * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / n * √(2 * ((k : ℝ) / n) + 1)) ≤
      ∑ k ∈ Finset.Icc 1 n, √((2 * (k : ℝ) + n) / n) * ((k : ℝ) / (n * (n + sin k))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← term_eq (by omega) k (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg k) ?_ ?_
  · nlinarith [neg_one_le_sin (k : ℝ)]
  · nlinarith [sin_le_one (k : ℝ)]

/-- n ≥ 2 のとき，-1 ≤ sin k ≤ 1 より
Σ_{k=1}^n √((2k + n)/n) · k/(n(n + sin k)) ≤ (1/n) Σ_{k=1}^n √(2k/n + 1) · k/(n - 1)。
右辺を n/(n - 1) · (1/n) Σ_{k=1}^n (k/n)√(2(k/n) + 1) の形で書く。 -/
theorem le_upper {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, √((2 * (k : ℝ) + n) / n) * ((k : ℝ) / (n * (n + sin k))) ≤
      n / (n + -1) * (1 / n * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / n * √(2 * ((k : ℝ) / n) + 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← term_eq (by omega) k (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by nlinarith) ?_
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    (by linarith [neg_one_le_sin (k : ℝ)] : (0 : ℝ) ≤ sin k + 1)]

/-- 区分求積法：(1/n) Σ_{k=1}^n (k/n)√(2(k/n) + 1) → ∫₀¹ x√(2x + 1) dx。 -/
theorem tendsto_riemannSum_mul_sqrt :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / n * √(2 * ((k : ℝ) / n) + 1)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, x * √(2 * x + 1))) :=
  NyushiMath.tendsto_sum_Icc_div (f := fun x ↦ x * √(2 * x + 1)) (by fun_prop)

/-- 2x + 1 = y と置換して ∫₀¹ x√(2x + 1) dx = (1/4) ∫₁³ (y - 1)√y dy。 -/
theorem integral_subst :
    ∫ x in (0 : ℝ)..1, x * √(2 * x + 1) = 1 / 4 * ∫ y in (1 : ℝ)..3, (y - 1) * √y := by
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun y : ℝ ↦ 1 / 2 * ((y - 1) * √y)) two_ne_zero 1
  rw [show (2 : ℝ) * 0 + 1 = 1 by norm_num, show (2 : ℝ) * 1 + 1 = 3 by norm_num,
    intervalIntegral.integral_const_mul, smul_eq_mul] at h
  calc ∫ x in (0 : ℝ)..1, x * √(2 * x + 1)
      = ∫ x in (0 : ℝ)..1, 1 / 2 * ((2 * x + 1 - 1) * √(2 * x + 1)) :=
        intervalIntegral.integral_congr fun x _ ↦ by ring
    _ = 1 / 4 * ∫ y in (1 : ℝ)..3, (y - 1) * √y := by
        rw [intervalIntegral.integral_const_mul, h, intervalIntegral.integral_const_mul]
        ring

/-- ∫₁³ (y - 1)√y dy = [(2/5)y^{5/2} - (2/3)y^{3/2}]₁³ = (8/5)√3 + 4/15。 -/
theorem integral_sub_one_mul_sqrt :
    ∫ y in (1 : ℝ)..3, (y - 1) * √y = 8 / 5 * √3 + 4 / 15 := by
  have h : ∫ y in (1 : ℝ)..3, (y - 1) * √y =
      ∫ y in (1 : ℝ)..3, (y ^ (3 / 2 : ℝ) - y ^ (1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hy0, rpow_one]
    ring
  rw [h, intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)),
    integral_rpow (Or.inl (by norm_num)), integral_rpow (Or.inl (by norm_num))]
  have h52 : (3 : ℝ) ^ (3 / 2 + 1 : ℝ) = 9 * √3 := by
    rw [show (3 / 2 + 1 : ℝ) = 2 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_two,
      ← sqrt_eq_rpow]
    norm_num
  have h32 : (3 : ℝ) ^ (1 / 2 + 1 : ℝ) = 3 * √3 := by
    rw [show (1 / 2 + 1 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one,
      ← sqrt_eq_rpow]
  rw [h52, h32, one_rpow, one_rpow]
  ring

/-- ∫₀¹ x√(2x + 1) dx = (1/4)((8/5)√3 + 4/15) = 2√3/5 + 1/15。 -/
theorem integral_eq : ∫ x in (0 : ℝ)..1, x * √(2 * x + 1) = 2 * √3 / 5 + 1 / 15 := by
  rw [integral_subst, integral_sub_one_mul_sqrt]
  ring

/-- (2) lim_{n→∞} Σ_{k=1}^{n} √((2k + n)/n) · k/(n(n + sin k)) = 2√3/5 + 1/15。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        √((2 * (k : ℝ) + n) / n) * ((k : ℝ) / (n * (n + sin k))))
      atTop (𝓝 (2 * √3 / 5 + 1 / 15)) := by
  -- n/(n + 1) → 1，n/(n - 1) → 1 と区分求積法により，はさみうちの両側は ∫₀¹ x√(2x + 1) dx に収束。
  have hl := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul tendsto_riemannSum_mul_sqrt
  have hu := (tendsto_natCast_div_add_atTop (-1 : ℝ)).mul tendsto_riemannSum_mul_sqrt
  rw [one_mul, integral_eq] at hl hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (eventually_atTop.mpr ⟨2, fun n hn ↦ lower_le hn⟩)
    (eventually_atTop.mpr ⟨2, fun n hn ↦ le_upper hn⟩)

end NyushiMath.YNU.Y2026.LateScience.Problem01
