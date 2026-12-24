module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 慶應義塾大学 2025年度入試 理工学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem04/README.md)

3/2 乗は実数の指数の累乗 `x ^ (3 / 2 : ℝ)` で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem04

open Filter Finset Real
open scoped Topology

/-- I_n = ∫_1^n (1/x)^(3/2) dx。 -/
noncomputable def I (n : ℕ) : ℝ := ∫ x in (1 : ℝ)..n, (1 / x) ^ (3 / 2 : ℝ)

/-- S_n = Σ_{k=1}^n (1/k)^(3/2)。 -/
noncomputable def S (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (1 / (k : ℝ)) ^ (3 / 2 : ℝ)

/-- (5) の条件：f は微分可能で，区間 [0, 2π] で f' は連続かつ |f'(x)| ≦ M。 -/
def IsF (M : ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ ContinuousOn (deriv f) (Set.Icc 0 (2 * π)) ∧
    ∀ x ∈ Set.Icc 0 (2 * π), |deriv f x| ≤ M

/-- a_k = ∫_0^{2π} f(x) cos kx dx。 -/
noncomputable def a (f : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x in 0..2 * π, f x * cos (k * x)

/-- T_n = Σ_{k=1}^n |a_k|^(3/2)。 -/
noncomputable def T (f : ℝ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, |a f k| ^ (3 / 2 : ℝ)

/-- x > 0 のとき (1/x)^(3/2) = 1/(x√x)。 -/
theorem one_div_rpow_three_halves {x : ℝ} (hx : 0 < x) : (1 / x) ^ (3 / 2 : ℝ) = 1 / (x * √x) := by
  rw [div_rpow zero_le_one hx.le, one_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    rpow_add hx, rpow_one, ← sqrt_eq_rpow]

/-- x > 0 で (1/x)^(3/2) は連続。 -/
theorem continuousOn_one_div_rpow :
    ContinuousOn (fun x : ℝ ↦ (1 / x) ^ (3 / 2 : ℝ)) (Set.Ioi 0) :=
  (continuousOn_const.div continuousOn_id fun _ hx ↦ (Set.mem_Ioi.1 hx).ne').rpow_const
    fun _ _ ↦ Or.inr (by norm_num)

/-- a, b > 0 のとき ∫_a^b (1/x)^(3/2) dx は存在する。 -/
theorem intervalIntegrable_one_div_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ ↦ (1 / x) ^ (3 / 2 : ℝ)) MeasureTheory.volume a b :=
  ContinuousOn.intervalIntegrable <| continuousOn_one_div_rpow.mono fun _ hx ↦
    (lt_min ha hb).trans_le hx.1

/-- a, b > 0 のとき ∫_a^b (1/x)^(3/2) dx = [-2/√x]_a^b = 2/√a - 2/√b。 -/
theorem integral_one_div_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, (1 / x) ^ (3 / 2 : ℝ) = 2 / √a - 2 / √b := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x ↦ -(2 / √x)) ((1 / x) ^ (3 / 2 : ℝ)) x := by
    intro x hx
    have hx : 0 < x := (lt_min ha hb).trans_le hx.1
    have hs : √x ≠ 0 := (sqrt_pos.2 hx).ne'
    convert (((hasDerivAt_sqrt hx.ne').inv hs).const_mul (-2)) using 1
    · ext y
      simp [div_eq_mul_inv]
    · rw [one_div_rpow_three_halves hx, sq_sqrt hx.le]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_one_div_rpow ha hb)]
  ring

/-- (1) (ト) n → ∞ のとき I_n → 2。 -/
theorem part1 : Tendsto I atTop (𝓝 2) := by
  have h : Tendsto (fun n : ℕ ↦ 2 - 2 / √(n : ℝ)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [I, integral_one_div_rpow one_pos (by exact_mod_cast hn), sqrt_one, div_one]

/-- k ≧ 1 のとき，k ≦ x ≦ k + 1 で (1/(k + 1))^(3/2) ≦ (1/x)^(3/2) だから
(1/(k + 1))^(3/2) ≦ ∫_k^{k+1} (1/x)^(3/2) dx。 -/
theorem term_le_integral {k : ℕ} (hk : 1 ≤ k) :
    (1 / ((k + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤
      ∫ x in (k : ℝ)..(k + 1 : ℕ), (1 / x) ^ (3 / 2 : ℝ) := by
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast hk
  have hk₁ : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h := intervalIntegral.integral_mono_on (a := (k : ℝ)) (b := (k + 1 : ℕ))
    (f := fun _ ↦ (1 / ((k + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) (by push_cast; linarith)
    intervalIntegrable_const (intervalIntegrable_one_div_rpow hk₀ hk₁) fun x hx ↦
      rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (hk₀.trans_le hx.1) hx.2)
        (by norm_num)
  simpa using h

/-- S_2 = 1 + √2/4。 -/
theorem S_two : S 2 = 1 + √2 / 4 := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  rw [S, sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton,
    one_div_rpow_three_halves (by norm_num), one_div_rpow_three_halves (by norm_num)]
  norm_num
  field_simp
  linarith

/-- n ≧ 2 のとき S_n ≦ 1 + √2/4 + ∫_2^n (1/x)^(3/2) dx（k = 3, …, n の項を積分と比べて足す）。 -/
theorem S_le_integral {n : ℕ} (hn : 2 ≤ n) :
    S n ≤ 1 + √2 / 4 + ∫ x in (2 : ℝ)..n, (1 / x) ^ (3 / 2 : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [S_two]
  | succ m hm ih =>
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by lia : 0 < m)
    have hS : S (m + 1) = S m + (1 / ((m + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) :=
      sum_Icc_succ_top (by lia) _
    rw [hS, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_one_div_rpow two_pos hm₀)
      (intervalIntegrable_one_div_rpow hm₀ (by positivity))]
    linarith [term_le_integral (by lia : 1 ≤ m)]

/-- (2) すべての自然数 n に対して S_n < 1 + 5√2/4。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : S n < 1 + 5 * √2 / 4 := by
  rcases hn.eq_or_lt with rfl | hn
  · simp [S]
  · have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by lia : 0 < n)
    have h := S_le_integral hn
    rw [integral_one_div_rpow two_pos hn₀, div_sqrt] at h
    have : 0 < 2 / √(n : ℝ) := by positivity
    linarith

/-- (3) (ナ) ∫_0^{π/2} x cos 5x dx = π/10 - 1/25。 -/
theorem part3 : ∫ x in 0..π / 2, x * cos (5 * x) = π / 10 - 1 / 25 := by
  have h : 5 * (π / 2) = π / 2 + 2 * π := by ring
  rw [NyushiMath.integral_mul_cos_mul (by norm_num), h, sin_add_two_pi, cos_add_two_pi,
    sin_pi_div_two, cos_pi_div_two, mul_zero, sin_zero, cos_zero]
  ring

/-- 自然数 j に対して ∫_{jπ}^{(j+1)π} |sin t| dt = ∫_0^π sin t dt = 2。 -/
theorem integral_abs_sin (j : ℕ) :
    ∫ t in (j * π)..((j + 1 : ℕ) * π), |sin t| = 2 := by
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := π) (fun t ↦ |sin t|) (j * π)
  rw [zero_add, show π + j * π = (j + 1 : ℕ) * π by push_cast; ring] at h
  have h2 : ∫ t in 0..π, sin t = 2 := by
    rw [integral_sin, cos_zero, cos_pi]
    norm_num
  rw [← h, ← h2]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le pi_pos.le] at ht
  simp only [sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_of_nonneg (sin_nonneg_of_mem_Icc ht)

/-- (4) (ニ) 自然数 k に対して ∫_0^{2π} |sin kx| dx = 4。 -/
theorem part4 (k : ℕ) (hk : 1 ≤ k) : ∫ x in 0..2 * π, |sin (k * x)| = 4 := by
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (by lia : k ≠ 0)
  -- kx = t とおき，区間を長さ π の 2k 個に分ける
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 2 * k)
    (f := fun t ↦ |sin t|) (μ := MeasureTheory.volume) (a := fun j : ℕ ↦ (j : ℝ) * π)
    fun j _ ↦ continuous_sin.abs.intervalIntegrable _ _
  simp only [integral_abs_sin, sum_const, card_range, nsmul_eq_mul] at hsum
  rw [intervalIntegral.integral_comp_mul_left (fun t ↦ |sin t|) hk₀, smul_eq_mul,
    show (k : ℝ) * 0 = (0 : ℕ) * π by simp,
    show (k : ℝ) * (2 * π) = (2 * k : ℕ) * π by push_cast; ring, ← hsum]
  push_cast
  field_simp
  norm_num

/-- 部分積分：a_k = [f(x) sin kx / k]_0^{2π} - (1/k)∫_0^{2π} f'(x) sin kx dx
= -(1/k)∫_0^{2π} f'(x) sin kx dx。 -/
theorem a_eq {M : ℝ} {f : ℝ → ℝ} (hf : IsF M f) {k : ℕ} (hk : 1 ≤ k) :
    a f k = -(1 / k * ∫ x in 0..2 * π, deriv f x * sin (k * x)) := by
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (by lia : k ≠ 0)
  have hv (x : ℝ) : HasDerivAt (fun x ↦ 1 / k * sin (k * x)) (cos (k * x)) x := by
    have hl : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) k x := by
      simpa using (hasDerivAt_id x).const_mul (k : ℝ)
    convert hl.sin.const_mul (1 / (k : ℝ)) using 1
    field_simp
  have hs : sin (k * (2 * π)) = 0 := by
    rw [show (k : ℝ) * (2 * π) = (2 * k : ℕ) * π by push_cast; ring, sin_nat_mul_pi]
  rw [a, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hf.1 x).hasDerivAt) (fun x _ ↦ hv x)
    (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le two_pi_pos.le]; exact hf.2.1))
    ((by fun_prop : Continuous _).intervalIntegrable _ _), hs, mul_zero (k : ℝ), sin_zero,
    ← intervalIntegral.integral_const_mul]
  simp only [mul_zero, sub_self, zero_sub, mul_left_comm]

/-- |∫_0^{2π} f'(x) sin kx dx| ≦ ∫_0^{2π} |f'(x)||sin kx| dx ≦ ∫_0^{2π} M|sin kx| dx = 4M。 -/
theorem abs_integral_deriv_mul_sin_le {M : ℝ} {f : ℝ → ℝ} (hf : IsF M f) {k : ℕ} (hk : 1 ≤ k) :
    |∫ x in 0..2 * π, deriv f x * sin (k * x)| ≤ 4 * M := by
  have hc : ContinuousOn (fun x ↦ |deriv f x * sin (k * x)|) (Set.uIcc 0 (2 * π)) := by
    rw [Set.uIcc_of_le two_pi_pos.le]
    exact (hf.2.1.mul (by fun_prop : Continuous fun x : ℝ ↦ sin (k * x)).continuousOn).abs
  calc
    _ ≤ ∫ x in 0..2 * π, |deriv f x * sin (k * x)| :=
      intervalIntegral.abs_integral_le_integral_abs two_pi_pos.le
    _ ≤ ∫ x in 0..2 * π, M * |sin (k * x)| := by
      refine intervalIntegral.integral_mono_on two_pi_pos.le hc.intervalIntegrable
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x hx ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hf.2.2 x hx) (abs_nonneg _)
    _ = 4 * M := by rw [intervalIntegral.integral_const_mul, part4 k hk, mul_comm]

/-- |a_k| ≦ 4M/k。 -/
theorem abs_a_le {M : ℝ} {f : ℝ → ℝ} (hf : IsF M f) {k : ℕ} (hk : 1 ≤ k) :
    |a f k| ≤ 4 * M * (1 / k) := by
  rw [a_eq hf hk, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / k), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_integral_deriv_mul_sin_le hf hk) (by positivity)

/-- 4^(3/2) = 8。 -/
theorem four_rpow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two]
  norm_num

/-- T_n ≦ Σ_{k=1}^n (4M/k)^(3/2) = 8M^(3/2) S_n。 -/
theorem T_le {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ} (hf : IsF M f) (n : ℕ) :
    T f n ≤ 8 * M ^ (3 / 2 : ℝ) * S n := by
  rw [T, S, mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  rw [← four_rpow, ← mul_rpow (by norm_num) hM.le, ← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow (abs_nonneg _) (abs_a_le hf (mem_Icc.1 hk).1) (by norm_num)

/-- (5) すべての自然数 n に対して T_n < 23M^(3/2)。 -/
theorem part5 {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ} (hf : IsF M f) (n : ℕ) (hn : 1 ≤ n) :
    T f n < 23 * M ^ (3 / 2 : ℝ) := by
  have hM' : 0 < M ^ (3 / 2 : ℝ) := rpow_pos_of_pos hM _
  have h2 : √2 < 3 / 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  calc
    T f n ≤ 8 * M ^ (3 / 2 : ℝ) * S n := T_le hM hf n
    _ < 8 * M ^ (3 / 2 : ℝ) * (1 + 5 * √2 / 4) := by gcongr; exact part2 n hn
    _ < 8 * M ^ (3 / 2 : ℝ) * (23 / 8) := by gcongr; linarith
    _ = 23 * M ^ (3 / 2 : ℝ) := by ring

namespace Alt.Induction

/-- k > 0 のとき 1/((k + 1)√(k + 1)) ≦ 2/√k - 2/√(k + 1)
（右辺は 2/(√k√(k + 1)(√k + √(k + 1))) で，√k ≦ √(k + 1)）。 -/
theorem one_div_mul_sqrt_le {k : ℝ} (hk : 0 < k) :
    1 / ((k + 1) * √(k + 1)) ≤ 2 / √k - 2 / √(k + 1) := by
  have hs : 0 < √k := sqrt_pos.2 hk
  have ht : 0 < √(k + 1) := sqrt_pos.2 (by linarith)
  have hst : √k ≤ √(k + 1) := sqrt_le_sqrt (by linarith)
  have hs2 : √k ^ 2 = k := sq_sqrt hk.le
  have ht2 : √(k + 1) ^ 2 = k + 1 := sq_sqrt (by linarith)
  have h : 2 / √k - 2 / √(k + 1) = 2 / (√k * √(k + 1) * (√k + √(k + 1))) := by
    rw [div_sub_div _ _ hs.ne' ht.ne', div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2 * √k * √(k + 1) * (ht2 - hs2)
  rw [h, div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : √k * (√k + √(k + 1)) ≤ 2 * (k + 1) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₁ ht.le]

/-- n ≧ 2 のとき S_n ≦ 1 + 5√2/4 - 2/√n（n についての帰納法）。 -/
theorem S_le {n : ℕ} (hn : 2 ≤ n) : S n ≤ 1 + 5 * √2 / 4 - 2 / √(n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [S_two, Nat.cast_ofNat, div_sqrt]
    linarith
  | succ m hm ih =>
    have hm₀ : (0 : ℝ) < m := by exact_mod_cast (by lia : 0 < m)
    have hS : S (m + 1) = S m + (1 / ((m + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) :=
      sum_Icc_succ_top (by lia) _
    rw [hS, one_div_rpow_three_halves (by positivity)]
    push_cast
    linarith [one_div_mul_sqrt_le hm₀]

/-- (2) 別解（数学的帰納法）：すべての自然数 n に対して S_n < 1 + 5√2/4。積分を使わず，
強めた不等式 S_n ≦ 1 + 5√2/4 - 2/√n（n ≧ 2）を示す。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : S n < 1 + 5 * √2 / 4 := by
  rcases hn.eq_or_lt with rfl | hn
  · simp [S]
  · have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by lia : 0 < n)
    have : 0 < 2 / √(n : ℝ) := by positivity
    linarith [S_le hn]

end Alt.Induction

end NyushiMath.Keio.Y2025.SciEng.Problem04
