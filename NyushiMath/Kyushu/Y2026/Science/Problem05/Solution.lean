module

public import Mathlib
import NyushiMath.Lib.LocalExtremum

/-!
# 九州大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Science.Problem05

open Filter Real Set Topology

/-- 関数 f(x) = ∫_x^{x+1} log(4t² + 1) dt。 -/
noncomputable def f (x : ℝ) : ℝ := ∫ t in x..x + 1, log (4 * t ^ 2 + 1)

/-- 被積分関数 log(4t² + 1) は連続（4t² + 1 > 0）。 -/
theorem continuous_integrand : Continuous fun t : ℝ ↦ log (4 * t ^ 2 + 1) :=
  Continuous.log (by fun_prop) fun t ↦ by positivity

/-- f'(x) = log{4(x + 1)² + 1} - log(4x² + 1)（積分区間の上端・下端での被積分関数の値の差）。 -/
theorem hasDerivAt_f (x : ℝ) :
    HasDerivAt f (log (4 * (x + 1) ^ 2 + 1) - log (4 * x ^ 2 + 1)) x := by
  have hc := continuous_integrand
  have hF : f = fun x ↦ (∫ t in (0 : ℝ)..x + 1, log (4 * t ^ 2 + 1)) -
      ∫ t in (0 : ℝ)..x, log (4 * t ^ 2 + 1) := by
    funext x
    rw [f, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [hF]
  have h1 := ((hc.integral_hasStrictDerivAt 0 (x + 1)).hasDerivAt).comp_add_const x 1
  have h2 := (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  exact h1.sub h2

/-- f'(x) > 0 ⇔ x > -1/2（log が単調増加なので真数どうしを比べる）。 -/
theorem deriv_pos_iff (x : ℝ) :
    0 < log (4 * (x + 1) ^ 2 + 1) - log (4 * x ^ 2 + 1) ↔ -1 / 2 < x := by
  rw [sub_pos, log_lt_log_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- f'(x) < 0 ⇔ x < -1/2（log が単調増加なので真数どうしを比べる）。 -/
theorem deriv_neg_iff (x : ℝ) :
    log (4 * (x + 1) ^ 2 + 1) - log (4 * x ^ 2 + 1) < 0 ↔ x < -1 / 2 := by
  rw [sub_neg, log_lt_log_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- f は x ≧ -1/2 で増加する。 -/
theorem strictMonoOn_f : StrictMonoOn f (Ici (-1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ ↦ (hasDerivAt_f x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_f x).deriv]
  exact (deriv_pos_iff x).2 hx

/-- f は x ≦ -1/2 で減少する。 -/
theorem strictAntiOn_f : StrictAntiOn f (Iic (-1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    (fun x _ ↦ (hasDerivAt_f x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_f x).deriv]
  exact (deriv_neg_iff x).2 hx

/-- 部分積分：∫_{-1/2}^{1/2} log(4t² + 1) dt = log 2 - ∫_{-1/2}^{1/2} 8t²/(4t² + 1) dt。 -/
theorem integral_by_parts :
    ∫ t in (-1 / 2 : ℝ)..1 / 2, log (4 * t ^ 2 + 1) =
      log 2 - ∫ t in (-1 / 2 : ℝ)..1 / 2, 8 * t ^ 2 / (4 * t ^ 2 + 1) := by
  have hu : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt (fun t ↦ log (4 * t ^ 2 + 1))
      (8 * t / (4 * t ^ 2 + 1)) t := by
    intro t _
    have h := (((hasDerivAt_pow 2 t).const_mul 4).add_const 1).log (by positivity)
    convert h using 1
    push_cast
    ring
  have hv : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦ t) 1 t :=
    fun t _ ↦ hasDerivAt_id t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (by
      apply Continuous.intervalIntegrable
      exact Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity)
    intervalIntegrable_const
  simp only [mul_one] at h
  rw [h]
  have e : ∀ t : ℝ, 8 * t / (4 * t ^ 2 + 1) * t = 8 * t ^ 2 / (4 * t ^ 2 + 1) := by
    intro t; ring
  simp only [e]
  norm_num
  ring

/-- ∫_{-1/2}^{1/2} 8t²/(4t² + 1) dt = 2 - π/2（分子の次数を下げ，arctan の積分に帰着）。 -/
theorem integral_rational :
    ∫ t in (-1 / 2 : ℝ)..1 / 2, 8 * t ^ 2 / (4 * t ^ 2 + 1) = 2 - π / 2 := by
  have e : ∀ t : ℝ, 8 * t ^ 2 / (4 * t ^ 2 + 1) = 2 - 2 * (1 / (1 + (2 * t) ^ 2)) := by
    intro t
    have : (4 * t ^ 2 + 1) ≠ 0 := by positivity
    field_simp
    ring
  simp only [e]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((Continuous.intervalIntegrable (by
      exact Continuous.div continuous_const (by fun_prop) fun t ↦ by positivity) _ _).const_mul 2),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u ↦ 1 / (1 + u ^ 2)) two_ne_zero]
  norm_num [integral_one_div_one_add_sq, arctan_one]
  ring

/-- (1) f が極値をとるのは x = -1/2 のときだけで，そこで極小値 log 2 + π/2 - 2 をとる
（極大値はとらない）。 -/
theorem part1 :
    {x | IsLocalMin f x} = {-1 / 2} ∧ {x | IsLocalMax f x} = ∅ ∧
      f (-1 / 2) = log 2 + π / 2 - 2 := by
  -- 増減表：x = -1/2 の左で減少，右で増加
  have hmin : ∀ y, y ≠ -1 / 2 → f (-1 / 2) < f y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · exact strictAntiOn_f (mem_Iic.2 h.le) (mem_Iic.2 le_rfl) h
    · exact strictMonoOn_f (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hx
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact NyushiMath.not_isLocalMin_of_strictAntiOn (a := x - 1) (b := -1 / 2)
          ⟨by linarith, h⟩ (strictAntiOn_f.mono Icc_subset_Iic_self) hx
      · exact NyushiMath.not_isLocalMin_of_strictMonoOn (a := -1 / 2) (b := x + 1)
          ⟨h, by linarith⟩ (strictMonoOn_f.mono Icc_subset_Ici_self) hx
    · rintro rfl
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rcases eq_or_ne y (-1 / 2) with rfl | hy
      · exact le_rfl
      · exact (hmin y hy).le
  · ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hx
    rcases lt_trichotomy x (-1 / 2) with h | rfl | h
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn (a := x - 1) (b := -1 / 2)
        ⟨by linarith, h⟩ (strictAntiOn_f.mono Icc_subset_Iic_self) hx
    · exact NyushiMath.not_isLocalMax_of_right
        (eventually_nhdsWithin_of_forall fun y hy ↦ hmin y (ne_of_gt hy)) hx
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn (a := -1 / 2) (b := x + 1)
        ⟨h, by linarith⟩ (strictMonoOn_f.mono Icc_subset_Ici_self) hx
  · -- 極小値の計算（部分積分）
    have e : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [f, e, integral_by_parts, integral_rational]
    ring

/-- 平均値の定理：f(x) - f(x - 1) = f'(c) となる c が x - 1 < c < x にある。 -/
theorem exists_eq_deriv (x : ℝ) : ∃ c ∈ Ioo (x - 1) x,
    f x - f (x - 1) = log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1) := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f
    (fun c ↦ log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1)) (sub_one_lt x)
    (fun y _ ↦ (hasDerivAt_f y).continuousAt.continuousWithinAt) fun y _ ↦ hasDerivAt_f y
  refine ⟨c, hc, ?_⟩
  rw [h]
  ring

/-- f'(c) = log{1 + (8c + 4)/(4c² + 1)}（log の差を商の log にまとめる）。 -/
theorem log_sub_eq (c : ℝ) :
    log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1) =
      log (1 + (8 * c + 4) / (4 * c ^ 2 + 1)) := by
  have hc : 4 * c ^ 2 + 1 ≠ 0 := by positivity
  rw [← log_div (by positivity) hc]
  congr 1
  field_simp
  ring

/-- x > 1，x - 1 < c < x のとき，h = (8c + 4)/(4c² + 1) について
x(8x - 4)/(4x² + 1) < xh < x(8x + 4)/{4(x - 1)² + 1}。 -/
theorem bounds {x c : ℝ} (hx : 1 < x) (hc : c ∈ Ioo (x - 1) x) :
    x * (8 * x - 4) / (4 * x ^ 2 + 1) < x * ((8 * c + 4) / (4 * c ^ 2 + 1)) ∧
      x * ((8 * c + 4) / (4 * c ^ 2 + 1)) < x * (8 * x + 4) / (4 * (x - 1) ^ 2 + 1) := by
  obtain ⟨hc1, hc2⟩ := hc
  have hx0 : 0 < x := by linarith
  have hc0 : 0 < c := by linarith
  -- 分子の評価 8x - 4 < 8c + 4 < 8x + 4
  have hA : 8 * x - 4 < 8 * c + 4 := by linarith
  have hC : 8 * c + 4 < 8 * x + 4 := by linarith
  -- 分母の評価 4(x - 1)² + 1 < 4c² + 1 < 4x² + 1
  have hD : 4 * c ^ 2 + 1 < 4 * x ^ 2 + 1 := by nlinarith
  have hG : 4 * (x - 1) ^ 2 + 1 < 4 * c ^ 2 + 1 := by nlinarith
  rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · have h1 : (8 * x - 4) * (4 * c ^ 2 + 1) < (8 * c + 4) * (4 * x ^ 2 + 1) :=
      (mul_lt_mul_of_pos_right hA (by positivity)).trans
        (mul_lt_mul_of_pos_left hD (by linarith))
    nlinarith [mul_lt_mul_of_pos_left h1 hx0]
  · have h1 : (8 * c + 4) * (4 * (x - 1) ^ 2 + 1) < (8 * x + 4) * (4 * c ^ 2 + 1) :=
      (mul_lt_mul_of_pos_left hG (by linarith)).trans
        (mul_lt_mul_of_pos_right hC (by positivity))
    nlinarith [mul_lt_mul_of_pos_left h1 hx0]

/-- x(8x - 4)/(4x² + 1) → 2（分母分子を x² で割る）。 -/
theorem tendsto_lower :
    Tendsto (fun x : ℝ ↦ x * (8 * x - 4) / (4 * x ^ 2 + 1)) atTop (𝓝 2) := by
  have h : Tendsto (fun x : ℝ ↦ (8 - 4 * x⁻¹) / (4 + (x⁻¹) ^ 2)) atTop (𝓝 2) := by
    rw [show (2 : ℝ) = (8 - 4 * 0) / (4 + 0 ^ 2) by norm_num]
    exact ((tendsto_const_nhds (x := (8 : ℝ))).sub
      (tendsto_inv_atTop_zero.const_mul 4)).div
      ((tendsto_const_nhds (x := (4 : ℝ))).add (tendsto_inv_atTop_zero.pow 2)) (by norm_num)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp

/-- x(8x + 4)/{4(x - 1)² + 1} → 2（分母分子を x² で割る）。 -/
theorem tendsto_upper :
    Tendsto (fun x : ℝ ↦ x * (8 * x + 4) / (4 * (x - 1) ^ 2 + 1)) atTop (𝓝 2) := by
  have h : Tendsto (fun x : ℝ ↦ (8 + 4 * x⁻¹) / (4 - 8 * x⁻¹ + 5 * (x⁻¹) ^ 2)) atTop
      (𝓝 2) := by
    rw [show (2 : ℝ) = (8 + 4 * 0) / (4 - 8 * 0 + 5 * 0 ^ 2) by norm_num]
    exact ((tendsto_const_nhds (x := (8 : ℝ))).add
      (tendsto_inv_atTop_zero.const_mul 4)).div
      (((tendsto_const_nhds (x := (4 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul 8)).add
        ((tendsto_inv_atTop_zero.pow 2).const_mul 5)) (by norm_num)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hd : 4 - 8 * x⁻¹ + 5 * x⁻¹ ^ 2 = (4 * (x - 1) ^ 2 + 1) / x ^ 2 := by
    field_simp
    ring
  have : 4 * (x - 1) ^ 2 + 1 ≠ 0 := by positivity
  rw [hd]
  field_simp

/-- h → 0（h ≠ 0）のとき log(1 + h)/h → 1。 -/
theorem tendsto_log_one_add_div :
    Tendsto (fun h : ℝ ↦ log (1 + h) / h) (𝓝[≠] 0) (𝓝 1) := by
  have := (hasDerivAt_log one_ne_zero).tendsto_slope_zero
  simp only [log_one, sub_zero, inv_one, smul_eq_mul] at this
  refine this.congr fun h ↦ ?_
  ring

/-- (2) x → ∞ のとき x{f(x) - f(x - 1)} → 2。 -/
theorem part2 : Tendsto (fun x ↦ x * (f x - f (x - 1))) atTop (𝓝 2) := by
  -- 平均値の定理で x - 1 < c < x をとり，h = (8c + 4)/(4c² + 1) とおく
  choose c hc hfc using exists_eq_deriv
  set h : ℝ → ℝ := fun x ↦ (8 * c x + 4) / (4 * c x ^ 2 + 1)
  have hpos : ∀ᶠ x in atTop, 0 < h x := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    have : 0 < c x := by linarith [(hc x).1]
    positivity
  -- はさみうちで xh → 2
  have hxh : Tendsto (fun x ↦ x * h x) atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_lower tendsto_upper ?_ ?_
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact (bounds hx (hc x)).1.le
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact (bounds hx (hc x)).2.le
  -- h → +0
  have h0 : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hpos.mono fun x hx ↦ hx.ne'⟩
    have := hxh.mul tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  -- x{f(x) - f(x - 1)} = xh・log(1 + h)/h
  have := hxh.mul (tendsto_log_one_add_div.comp h0)
  rw [mul_one] at this
  refine this.congr' ?_
  have key : ∀ a b L : ℝ, b ≠ 0 → a * b * (L / b) = a * L := by
    intro a b L hb
    field_simp
  filter_upwards [hpos] with x hx
  simp only [Function.comp_apply]
  rw [hfc, log_sub_eq, key _ _ _ hx.ne']

namespace Alt.SqueezeByC

/-- c(8c + 4)/(4c² + 1) → 2（c → ∞。分母分子を c² で割る）。 -/
theorem tendsto_mul_ratio :
    Tendsto (fun c : ℝ ↦ c * ((8 * c + 4) / (4 * c ^ 2 + 1))) atTop (𝓝 2) := by
  have h : Tendsto (fun c : ℝ ↦ (8 + 4 * c⁻¹) / (4 + (c⁻¹) ^ 2)) atTop (𝓝 2) := by
    rw [show (2 : ℝ) = (8 + 4 * 0) / (4 + 0 ^ 2) by norm_num]
    exact ((tendsto_const_nhds (x := (8 : ℝ))).add
      (tendsto_inv_atTop_zero.const_mul 4)).div
      ((tendsto_const_nhds (x := (4 : ℝ))).add (tendsto_inv_atTop_zero.pow 2)) (by norm_num)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  field_simp

/-- c → ∞ のとき c f'(c) → 2（c f'(c) = c・(8c + 4)/(4c² + 1)・log(1 + h)/h，
h = (8c + 4)/(4c² + 1) → +0）。 -/
theorem tendsto_mul_deriv :
    Tendsto (fun c : ℝ ↦ c * (log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1))) atTop
      (𝓝 2) := by
  set h : ℝ → ℝ := fun c ↦ (8 * c + 4) / (4 * c ^ 2 + 1)
  have hpos : ∀ᶠ c in atTop, 0 < h c := by
    filter_upwards [eventually_gt_atTop 0] with c hc
    positivity
  -- h → +0
  have h0 : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hpos.mono fun c hc ↦ hc.ne'⟩
    have := tendsto_mul_ratio.mul tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    simp only [h]
    field_simp
  have := tendsto_mul_ratio.mul (tendsto_log_one_add_div.comp h0)
  rw [mul_one] at this
  refine this.congr' ?_
  have key : ∀ a b L : ℝ, b ≠ 0 → a * b * (L / b) = a * L := by
    intro a b L hb
    field_simp
  filter_upwards [hpos] with c hc
  simp only [Function.comp_apply]
  rw [log_sub_eq, key _ _ _ hc.ne']

/-- c → ∞ のとき (c + 1) f'(c) → 2（(c + 1) f'(c) = (1 + 1/c)・c f'(c)）。 -/
theorem tendsto_succ_mul_deriv :
    Tendsto (fun c : ℝ ↦ (c + 1) * (log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1)))
      atTop (𝓝 2) := by
  have := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero |>.mul
    tendsto_mul_deriv
  rw [add_zero, one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  field_simp

/-- x > 1，x - 1 < c < x のとき c f'(c) < x f'(c) < (c + 1) f'(c)（f'(c) > 0）。 -/
theorem bounds {x c : ℝ} (hx : 1 < x) (hc : c ∈ Ioo (x - 1) x) :
    c * (log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1)) <
        x * (log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1)) ∧
      x * (log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1)) <
        (c + 1) * (log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1)) := by
  obtain ⟨hc1, hc2⟩ := hc
  have hd : 0 < log (4 * (c + 1) ^ 2 + 1) - log (4 * c ^ 2 + 1) :=
    (deriv_pos_iff c).2 (by linarith)
  exact ⟨mul_lt_mul_of_pos_right hc2 hd, mul_lt_mul_of_pos_right (by linarith) hd⟩

/-- (2) 別解（c についての極限とはさみうち）：x → ∞ のとき x{f(x) - f(x - 1)} → 2。 -/
theorem part2 : Tendsto (fun x ↦ x * (f x - f (x - 1))) atTop (𝓝 2) := by
  -- 平均値の定理で x - 1 < c < x をとる
  choose c hc hfc using exists_eq_deriv
  -- x → ∞ のとき c → ∞
  have hc_top : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun x ↦ (hc x).1.le) (tendsto_atTop_add_const_right _ _ tendsto_id)
  -- c f'(c) < x{f(x) - f(x - 1)} < (c + 1) f'(c) ではさむ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_mul_deriv.comp hc_top)
    (tendsto_succ_mul_deriv.comp hc_top) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    rw [Function.comp_apply, hfc]
    exact (bounds hx (hc x)).1.le
  · filter_upwards [eventually_gt_atTop 1] with x hx
    rw [Function.comp_apply, hfc]
    exact (bounds hx (hc x)).2.le

end Alt.SqueezeByC

end NyushiMath.Kyushu.Y2026.Science.Problem05
