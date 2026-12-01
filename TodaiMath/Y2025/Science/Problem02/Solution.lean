module

public import Mathlib

/-!
# 2025年度入試 理科 第2問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem02/README.md)

方針：y = x^(1/n) とおく。相加相乗平均より log((1 + y)/2) ≥ log √y = (log x)/(2n)，
(1) より log((1 + y)/2) ≤ (y - 1)/2 であり，y = e^u（u = (log x)/n）と
e^u - 1 ≤ u + u² から上からも評価できる。積分して n 倍すると，
(1/2)∫₁² log x dx と (1/2)∫₁² log x dx + 1/(2n) ではさまれる。
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem02

open Filter Topology Real

/-- (1) x > 0 のとき log x ≤ x - 1。 -/
theorem part1 (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 :=
  Real.log_le_sub_one_of_pos hx

/-- 被積分関数 log((1 + x^(1/n))/2)。 -/
noncomputable def g (n : ℕ) (x : ℝ) : ℝ := Real.log ((1 + x ^ ((1 : ℝ) / n)) / 2)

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

/-- log は区間 [1, 2] 上で積分可能。 -/
theorem intervalIntegrable_log₁₂ : IntervalIntegrable Real.log MeasureTheory.volume 1 2 := by
  apply ContinuousOn.intervalIntegrable
  apply Real.continuousOn_log.mono
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  linarith [hx.1]

/-- ∫₁² log x dx = 2 log 2 - 1。 -/
theorem integral_log₁₂ : ∫ x in (1 : ℝ)..2, Real.log x = 2 * Real.log 2 - 1 := by
  rw [integral_log]
  simp
  ring

/-- (2) n ∫₁² log((1 + x^(1/n))/2) dx → log 2 - 1/2。 -/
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
      intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_log₁₂.div_const _)
        (intervalIntegrable_g n) fun x hx ↦ (g_bounds n hn x hx).1
    rw [intervalIntegral.integral_div, integral_log₁₂] at hle
    change _ ≤ (n : ℝ) * ∫ x in (1 : ℝ)..2, g n x
    calc Real.log 2 - 1 / 2 = n * ((2 * Real.log 2 - 1) / (2 * n)) := by field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : ∫ x in (1 : ℝ)..2, g n x ≤
        ∫ x in (1 : ℝ)..2, (Real.log x / (2 * n) + 1 / (2 * n ^ 2)) :=
      intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_g n)
        ((intervalIntegrable_log₁₂.div_const _).add intervalIntegrable_const)
        fun x hx ↦ (g_bounds n hn x hx).2
    rw [intervalIntegral.integral_add (intervalIntegrable_log₁₂.div_const _)
      intervalIntegrable_const, intervalIntegral.integral_div, integral_log₁₂,
      intervalIntegral.integral_const, smul_eq_mul] at hle
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hle
    change (n : ℝ) * ∫ x in (1 : ℝ)..2, g n x ≤ _
    calc (n : ℝ) * ∫ x in (1 : ℝ)..2, g n x
        ≤ n * ((2 * Real.log 2 - 1) / (2 * n) + 1 / (2 * n ^ 2)) := by gcongr
      _ = _ := by field_simp

end TodaiMath.Y2025.Science.Problem02
