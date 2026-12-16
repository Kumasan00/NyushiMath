module

public import Mathlib

/-!
# 東京大学 2025年度入試 理科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Science.Problem02

open Filter Topology Real

/-- (1) x > 0 のとき log x ≤ x - 1。 -/
theorem part1 (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 :=
  Real.log_le_sub_one_of_pos hx

/-- 被積分関数 log((1 + x^(1/n))/2)。 -/
noncomputable def g (n : ℕ) (x : ℝ) : ℝ := Real.log ((1 + x ^ ((1 : ℝ) / n)) / 2)

/-- 1 ≤ x ≤ 2 における相加平均・相乗平均による下からの評価：(log x)/(2n) ≤ g_n(x)。 -/
theorem g_lower (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) : Real.log x / (2 * n) ≤ g n x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hz : 0 < x ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hx0 _
  -- 相加相乗平均：√z ≤ (1 + z)/2。
  have hle : √(x ^ ((1 : ℝ) / n)) ≤ (1 + x ^ ((1 : ℝ) / n)) / 2 := by
    nlinarith [Real.sq_sqrt hz.le, sq_nonneg (√(x ^ ((1 : ℝ) / n)) - 1)]
  calc Real.log x / (2 * n) = Real.log √(x ^ ((1 : ℝ) / n)) := by
        rw [Real.log_sqrt hz.le, Real.log_rpow hx0]; ring
    _ ≤ g n x := Real.log_le_log (Real.sqrt_pos.2 hz) hle

/-- (1) より，x > 0 のとき g_n(x) ≤ (x^(1/n) - 1)/2。 -/
theorem g_le (n : ℕ) (x : ℝ) (hx : 0 < x) : g n x ≤ (x ^ ((1 : ℝ) / n) - 1) / 2 := by
  have := part1 ((1 + x ^ ((1 : ℝ) / n)) / 2) (by positivity)
  unfold g
  linarith

/-- g_n は区間 [1, 2] 上で積分可能。 -/
theorem intervalIntegrable_g (n : ℕ) : IntervalIntegrable (g n) MeasureTheory.volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hpos := Real.rpow_pos_of_pos hx0 ((1 : ℝ) / n)
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.log _ (by positivity)
  exact (continuousAt_const.add (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne'))).div_const 2

/-- ∫₁² log x dx = 2 log 2 - 1。 -/
theorem integral_log₁₂ : ∫ x in (1 : ℝ)..2, Real.log x = 2 * Real.log 2 - 1 := by
  rw [integral_log]
  simp
  ring

/-- 下からの評価を積分して：n ≥ 1 のとき log 2 - 1/2 ≤ n ∫₁² g_n(x) dx。 -/
theorem le_mul_integral_g (n : ℕ) (hn : 0 < n) :
    Real.log 2 - 1 / 2 ≤ n * ∫ x in (1 : ℝ)..2, g n x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ∫ x in (1 : ℝ)..2, Real.log x / (2 * n) ≤ ∫ x in (1 : ℝ)..2, g n x :=
    intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegral.intervalIntegrable_log'.div_const _) (intervalIntegrable_g n)
      fun x hx ↦ g_lower n x hx
  rw [intervalIntegral.integral_div, integral_log₁₂] at hle
  calc Real.log 2 - 1 / 2 = n * ((2 * Real.log 2 - 1) / (2 * n)) := by field_simp
    _ ≤ _ := by gcongr

/-- 上からの評価の積分：n ≥ 1 のとき
n ∫₁² (x^(1/n) - 1)/2 dx = n/(n + 1) · (2^(1/n) - 1)/(1/n) - n/(2(n + 1))。 -/
theorem mul_integral_rpow_sub_one (n : ℕ) (hn : 0 < n) :
    n * ∫ x in (1 : ℝ)..2, (x ^ ((1 : ℝ) / n) - 1) / 2 =
      n / (n + 1) * (((2 : ℝ) ^ ((1 : ℝ) / n) - 1) / (1 / n)) - n / (2 * (n + 1)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos n).ne'
  have hr : (-1 : ℝ) < 1 / n := by linarith [one_div_nonneg.2 (Nat.cast_nonneg (α := ℝ) n)]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (intervalIntegral.intervalIntegrable_rpow' hr) intervalIntegrable_const,
    integral_rpow (Or.inl hr), intervalIntegral.integral_const, smul_eq_mul,
    Real.one_rpow, Real.rpow_add two_pos, Real.rpow_one]
  field_simp
  ring

/-- 微分係数の定義（2^x の x = 0 での微分係数が log 2）より，(2^(1/n) - 1)/(1/n) → log 2。 -/
theorem tendsto_two_rpow_sub_one_div :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ ((1 : ℝ) / n) - 1) / (1 / n)) atTop (𝓝 (Real.log 2)) := by
  have hd : HasDerivAt (fun h : ℝ ↦ (2 : ℝ) ^ h) (2 ^ (0 : ℝ) * Real.log 2) 0 :=
    (Real.hasStrictDerivAt_const_rpow two_pos 0).hasDerivAt
  rw [Real.rpow_zero, one_mul, hasDerivAt_iff_tendsto_slope] at hd
  have h1n : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact one_div_ne_zero (by positivity)
  refine (hd.comp h1n).congr fun n ↦ ?_
  simp only [Function.comp_apply, slope_def_field, Real.rpow_zero, sub_zero]

/-- (2) n ∫₁² log((1 + x^(1/n))/2) dx → log 2 - 1/2。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ n * ∫ x in (1 : ℝ)..2, Real.log ((1 + x ^ ((1 : ℝ) / n)) / 2))
      atTop (𝓝 (Real.log 2 - 1 / 2)) := by
  have hupper : Tendsto
      (fun n : ℕ ↦ n / (n + 1) * (((2 : ℝ) ^ ((1 : ℝ) / n) - 1) / (1 / n)) - n / (2 * (n + 1)))
      atTop (𝓝 (Real.log 2 - 1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (n + 1))) atTop (𝓝 (1 / 2)) := by
      refine (h1.div_const 2).congr fun n ↦ ?_
      rw [div_div, mul_comm]
    simpa using (h1.mul tendsto_two_rpow_sub_one_div).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact le_mul_integral_g n hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hr : (-1 : ℝ) < 1 / n := by linarith [one_div_nonneg.2 hn']
    rw [← mul_integral_rpow_sub_one n hn]
    change (n : ℝ) * ∫ x in (1 : ℝ)..2, g n x ≤ _
    refine mul_le_mul_of_nonneg_left ?_ hn'
    exact intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_g n)
      (((intervalIntegral.intervalIntegrable_rpow' hr).sub
        intervalIntegrable_const).div_const 2)
      fun x hx ↦ g_le n x (by linarith [hx.1])

namespace Alt.Taylor

/-- 1 ≤ x ≤ 2 における被積分関数のはさみうち：
(log x)/(2n) ≤ g_n(x) ≤ (log x)/(2n) + 1/(2n²)。 -/
theorem g_bounds (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    Real.log x / (2 * n) ≤ g n x ∧ g n x ≤ Real.log x / (2 * n) + 1 / (2 * n ^ 2) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx.1
  have hL1 : Real.log x < 1 := by
    have := Real.log_le_log hx0 hx.2
    linarith [Real.log_two_lt_d9]
  -- y = x^(1/n) = e^u，u = (log x)/n。
  set u := Real.log x / n with hu
  have hy : x ^ ((1 : ℝ) / n) = Real.exp u := by rw [Real.rpow_def_of_pos hx0, mul_one_div]
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / n := by rw [hu]; gcongr
  have hu1' : u ≤ 1 := hu1.trans (by rw [div_le_one (by positivity)]; exact hn')
  unfold g
  rw [hy]
  have hey : 0 < Real.exp u := Real.exp_pos u
  constructor
  · -- 相加相乗平均：√y ≤ (1 + y)/2。
    have hs := Real.sq_sqrt hey.le
    have hle : √(Real.exp u) ≤ (1 + Real.exp u) / 2 := by
      nlinarith [sq_nonneg (√(Real.exp u) - 1)]
    calc Real.log x / (2 * n) = Real.log √(Real.exp u) := by
          rw [Real.log_sqrt hey.le, Real.log_exp, hu]; ring
      _ ≤ _ := Real.log_le_log (Real.sqrt_pos.2 hey) hle
  · -- (1) と e^u - 1 - u ≤ u²。
    have h1 := part1 ((1 + Real.exp u) / 2) (by positivity)
    have h2 := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x := u)
      (by rw [abs_of_nonneg hu0]; exact hu1'))
    have h3 : u ^ 2 ≤ 1 / n ^ 2 := by
      calc u ^ 2 ≤ (1 / n) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
        _ = 1 / n ^ 2 := by ring
    have h4 : Real.log x / (2 * n) = u / 2 := by rw [hu]; ring
    rw [h4]
    have h5 : 1 / (2 * (n : ℝ) ^ 2) = 1 / n ^ 2 / 2 := by ring
    linarith

/-- (2) 別解（指数関数の2次の評価）：n ∫₁² log((1 + x^(1/n))/2) dx → log 2 - 1/2。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ n * ∫ x in (1 : ℝ)..2, Real.log ((1 + x ^ ((1 : ℝ) / n)) / 2))
      atTop (𝓝 (Real.log 2 - 1 / 2)) := by
  have hupper : Tendsto (fun n : ℕ ↦ Real.log 2 - 1 / 2 + 1 / 2 / (n : ℝ)) atTop
      (𝓝 (Real.log 2 - 1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : ∫ x in (1 : ℝ)..2, Real.log x / (2 * n) ≤ ∫ x in (1 : ℝ)..2, g n x :=
      intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegral.intervalIntegrable_log'.div_const _) (intervalIntegrable_g n)
        fun x hx ↦ (g_bounds n hn x hx).1
    rw [intervalIntegral.integral_div, integral_log₁₂] at hle
    change _ ≤ (n : ℝ) * ∫ x in (1 : ℝ)..2, g n x
    calc Real.log 2 - 1 / 2 = n * ((2 * Real.log 2 - 1) / (2 * n)) := by field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : ∫ x in (1 : ℝ)..2, g n x ≤
        ∫ x in (1 : ℝ)..2, (Real.log x / (2 * n) + 1 / (2 * n ^ 2)) :=
      intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_g n)
        ((intervalIntegral.intervalIntegrable_log'.div_const _).add intervalIntegrable_const)
        fun x hx ↦ (g_bounds n hn x hx).2
    rw [intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_log'.div_const _)
      intervalIntegrable_const, intervalIntegral.integral_div, integral_log₁₂,
      intervalIntegral.integral_const, smul_eq_mul] at hle
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hle
    change (n : ℝ) * ∫ x in (1 : ℝ)..2, g n x ≤ _
    calc (n : ℝ) * ∫ x in (1 : ℝ)..2, g n x
        ≤ n * ((2 * Real.log 2 - 1) / (2 * n) + 1 / (2 * n ^ 2)) := by gcongr
      _ = _ := by field_simp

end Alt.Taylor

namespace Alt.Reciprocal

/-- (1) を 1/z に当てはめて：z > 0 のとき z - 1 ≤ z log z。 -/
theorem sub_one_le_mul_log (z : ℝ) (hz : 0 < z) : z - 1 ≤ z * Real.log z := by
  have h := part1 (1 / z) (by positivity)
  rw [one_div, Real.log_inv] at h
  have h' : z * -Real.log z ≤ z * (z⁻¹ - 1) := mul_le_mul_of_nonneg_left h hz.le
  rw [mul_sub, mul_inv_cancel₀ hz.ne'] at h'
  linarith

/-- 1 ≤ x ≤ 2，n ≥ 1 のとき n g_n(x) ≤ 2^(1/n)/2 · log x。 -/
theorem mul_g_le (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    n * g n x ≤ (2 : ℝ) ^ ((1 : ℝ) / n) / 2 * Real.log x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 0 < x ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ ((1 : ℝ) / n)) = Real.log x / n := by
    rw [Real.log_rpow hx0]; ring
  have hz2 : x ^ ((1 : ℝ) / n) ≤ (2 : ℝ) ^ ((1 : ℝ) / n) :=
    Real.rpow_le_rpow hx0.le hx.2 (by positivity)
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx.1
  calc n * g n x ≤ n * ((x ^ ((1 : ℝ) / n) - 1) / 2) := by gcongr; exact g_le n x hx0
    _ ≤ n * (x ^ ((1 : ℝ) / n) * Real.log (x ^ ((1 : ℝ) / n)) / 2) := by
        gcongr; exact sub_one_le_mul_log _ hz
    _ = x ^ ((1 : ℝ) / n) / 2 * Real.log x := by rw [hlog]; field_simp
    _ ≤ (2 : ℝ) ^ ((1 : ℝ) / n) / 2 * Real.log x := by gcongr

/-- (2) 別解（(1) の逆数への適用）：n ∫₁² log((1 + x^(1/n))/2) dx → log 2 - 1/2。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ n * ∫ x in (1 : ℝ)..2, Real.log ((1 + x ^ ((1 : ℝ) / n)) / 2))
      atTop (𝓝 (Real.log 2 - 1 / 2)) := by
  have hupper : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / n) * (Real.log 2 - 1 / 2)) atTop
      (𝓝 (Real.log 2 - 1 / 2)) := by
    have h : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
      have := (Real.continuousAt_const_rpow (a := 2) (b := 0) two_ne_zero).tendsto.comp
        tendsto_one_div_atTop_nhds_zero_nat
      rwa [Real.rpow_zero] at this
    simpa using h.mul_const (Real.log 2 - 1 / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact le_mul_integral_g n hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    change (n : ℝ) * ∫ x in (1 : ℝ)..2, g n x ≤ _
    have hle : ∫ x in (1 : ℝ)..2, n * g n x ≤
        ∫ x in (1 : ℝ)..2, (2 : ℝ) ^ ((1 : ℝ) / n) / 2 * Real.log x :=
      intervalIntegral.integral_mono_on (by norm_num) ((intervalIntegrable_g n).const_mul _)
        (intervalIntegral.intervalIntegrable_log'.const_mul _) fun x hx ↦ mul_g_le n hn x hx
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_log₁₂] at hle
    linarith

end Alt.Reciprocal

namespace Alt.IntegrationByParts

/-- x > 0 のとき，g_n の導関数は (1/n) x^(1/n - 1)/(1 + x^(1/n))。 -/
theorem hasDerivAt_g (n : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (g n) (1 / n * x ^ ((1 : ℝ) / n - 1) / (1 + x ^ ((1 : ℝ) / n))) x := by
  have hz : 0 < x ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hx _
  have hz1 : 1 + x ^ ((1 : ℝ) / n) ≠ 0 := (add_pos one_pos hz).ne'
  have h := (((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / n) (Or.inl hx.ne')).const_add 1).div_const
    2).log (by positivity)
  convert h using 1
  · rfl
  · field_simp

/-- 部分積分：n ≥ 1 のとき
n ∫₁² g_n(x) dx = 2n log((1 + 2^(1/n))/2) - ∫₁² x^(1/n)/(1 + x^(1/n)) dx。 -/
theorem mul_integral_g_eq (n : ℕ) (hn : 0 < n) :
    n * ∫ x in (1 : ℝ)..2, g n x = 2 * n * Real.log ((1 + (2 : ℝ) ^ ((1 : ℝ) / n)) / 2) -
      ∫ x in (1 : ℝ)..2, x ^ ((1 : ℝ) / n) / (1 + x ^ ((1 : ℝ) / n)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hpos : ∀ x ∈ Set.uIcc (1 : ℝ) 2, 0 < x := fun x hx ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at hx; linarith [hx.1]
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ ((1 : ℝ) / n)) (Set.uIcc 1 2) :=
    fun x hx ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (hpos x hx).ne')).continuousWithinAt
  have hcont' : ContinuousOn (fun x : ℝ ↦ x ^ ((1 : ℝ) / n - 1)) (Set.uIcc 1 2) :=
    fun x hx ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (hpos x hx).ne')).continuousWithinAt
  have hden : ∀ x ∈ Set.uIcc (1 : ℝ) 2, 1 + x ^ ((1 : ℝ) / n) ≠ 0 := fun x hx ↦
    (by have := Real.rpow_pos_of_pos (hpos x hx) ((1 : ℝ) / n); positivity : (0 : ℝ) <
      1 + x ^ ((1 : ℝ) / n)).ne'
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := g n) (v := fun x ↦ x) (v' := fun _ ↦ 1)
    (fun x hx ↦ hasDerivAt_g n x (hpos x hx)) (fun x _ ↦ hasDerivAt_id x)
    ((continuousOn_const.mul hcont').div (continuousOn_const.add hcont) hden).intervalIntegrable
    intervalIntegrable_const
  simp only [mul_one] at hparts
  have hg1 : g n 1 = 0 := by simp [g]
  have hcongr : ∫ x in (1 : ℝ)..2,
      1 / n * x ^ ((1 : ℝ) / n - 1) / (1 + x ^ ((1 : ℝ) / n)) * x =
      ∫ x in (1 : ℝ)..2, 1 / n * (x ^ ((1 : ℝ) / n) / (1 + x ^ ((1 : ℝ) / n))) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hx0 := (hpos x hx).ne'
    rw [Real.rpow_sub_one hx0]
    field_simp
  rw [hparts, hg1, hcongr, intervalIntegral.integral_const_mul]
  unfold g
  field_simp
  ring

/-- k = (2^(1/n) - 1)/2 とおくと，log(1 + k)/k → 1 と (2^(1/n) - 1)/(1/n) → log 2 から
2n log((1 + 2^(1/n))/2) → log 2。 -/
theorem tendsto_two_mul_log :
    Tendsto (fun n : ℕ ↦ 2 * n * Real.log ((1 + (2 : ℝ) ^ ((1 : ℝ) / n)) / 2)) atTop
      (𝓝 (Real.log 2)) := by
  -- log y/(y - 1) → 1（y → 1）：log の y = 1 での微分係数。
  have hd := Real.hasDerivAt_log (x := 1) one_ne_zero
  rw [inv_one, hasDerivAt_iff_tendsto_slope] at hd
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
    have := (Real.continuousAt_const_rpow (a := 2) (b := 0) two_ne_zero).tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rwa [Real.rpow_zero] at this
  have hy : Tendsto (fun n : ℕ ↦ (1 + (2 : ℝ) ^ ((1 : ℝ) / n)) / 2) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((h2.const_add 1).div_const 2)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have := Real.one_lt_rpow (x := 2) (z := (1 : ℝ) / n) one_lt_two (by positivity)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      linarith
  have := tendsto_two_rpow_sub_one_div.mul (hd.comp hy)
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hk : (2 : ℝ) ^ ((1 : ℝ) / n) - 1 ≠ 0 :=
    (sub_pos.2 (Real.one_lt_rpow (x := 2) (z := (1 : ℝ) / n) one_lt_two (by positivity))).ne'
  simp only [Function.comp_apply, slope_def_field, Real.log_one, sub_zero]
  rw [show (1 + (2 : ℝ) ^ ((1 : ℝ) / n)) / 2 - 1 = ((2 : ℝ) ^ ((1 : ℝ) / n) - 1) / 2 by ring]
  field_simp

/-- t/(1 + t) は t > 0 で増加するので，1 ≤ x ≤ 2 のとき
1/2 ≤ x^(1/n)/(1 + x^(1/n)) ≤ 2^(1/n)/(1 + 2^(1/n))。 -/
theorem rpow_div_one_add_rpow_mem (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    1 / 2 ≤ x ^ ((1 : ℝ) / n) / (1 + x ^ ((1 : ℝ) / n)) ∧
      x ^ ((1 : ℝ) / n) / (1 + x ^ ((1 : ℝ) / n)) ≤
        (2 : ℝ) ^ ((1 : ℝ) / n) / (1 + (2 : ℝ) ^ ((1 : ℝ) / n)) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hr : (0 : ℝ) ≤ 1 / n := (one_div_pos.2 (Nat.cast_pos.2 hn)).le
  have h1 : 1 ≤ x ^ ((1 : ℝ) / n) := Real.one_le_rpow hx.1 hr
  have h2 : x ^ ((1 : ℝ) / n) ≤ (2 : ℝ) ^ ((1 : ℝ) / n) := Real.rpow_le_rpow hx0.le hx.2 hr
  constructor
  · rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- はさみうち：∫₁² x^(1/n)/(1 + x^(1/n)) dx → 1/2。 -/
theorem tendsto_integral_rpow_div :
    Tendsto (fun n : ℕ ↦ ∫ x in (1 : ℝ)..2, x ^ ((1 : ℝ) / n) / (1 + x ^ ((1 : ℝ) / n))) atTop
      (𝓝 (1 / 2)) := by
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / n)) atTop (𝓝 1) := by
    have := (Real.continuousAt_const_rpow (a := 2) (b := 0) two_ne_zero).tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat
    rwa [Real.rpow_zero] at this
  have hupper : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((1 : ℝ) / n) / (1 + (2 : ℝ) ^ ((1 : ℝ) / n)))
      atTop (𝓝 (1 / 2)) := by
    convert h2.div (h2.const_add 1) (by norm_num) using 2
    norm_num
  have hint : ∀ n : ℕ, IntervalIntegrable
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / n) / (1 + x ^ ((1 : ℝ) / n))) MeasureTheory.volume 1 2 := by
    intro n
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hpos := Real.rpow_pos_of_pos hx0 ((1 : ℝ) / n)
    have hc := Real.continuousAt_rpow_const x ((1 : ℝ) / n) (Or.inl hx0.ne')
    exact (hc.div (continuousAt_const.add hc) (add_pos one_pos hpos).ne').continuousWithinAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hint n)
      fun x hx ↦ (rpow_div_one_add_rpow_mem n hn x hx).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have := intervalIntegral.integral_mono_on (by norm_num) (hint n) intervalIntegrable_const
      fun x hx ↦ (rpow_div_one_add_rpow_mem n hn x hx).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- (2) 別解（部分積分）：n ∫₁² log((1 + x^(1/n))/2) dx → log 2 - 1/2。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ n * ∫ x in (1 : ℝ)..2, Real.log ((1 + x ^ ((1 : ℝ) / n)) / 2))
      atTop (𝓝 (Real.log 2 - 1 / 2)) := by
  refine (tendsto_two_mul_log.sub tendsto_integral_rpow_div).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (mul_integral_g_eq n hn).symm

end Alt.IntegrationByParts

end NyushiMath.Tokyo.Y2025.Science.Problem02
