module

public import Mathlib

/-!
# 北海道大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem03

open Filter Topology Real

/-- 定積分 I(a, n) = ∫₀^{2π} e^{ax} sin(nx) dx（a は実数，n は自然数）。 -/
noncomputable def I (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0)..(2 * π), Real.exp (a * x) * Real.sin (n * x)

/-- e^{ax} の導関数は a e^{ax}。 -/
theorem hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (a * x)) (a * Real.exp (a * x)) x := by
  refine (((hasDerivAt_id x).const_mul a).exp).congr_deriv ?_
  simp only [id_eq, mul_one]
  ring

/-- n が自然数なので sin(2πn) = 0。 -/
theorem sin_nat_mul_two_pi (n : ℕ) : Real.sin (n * (2 * π)) = 0 := by
  rw [show (n : ℝ) * (2 * π) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring]
  exact Real.sin_nat_mul_pi _

/-- (1) 1回目の部分積分：I(a, n) = (1 - e^{2πa})/n + (a/n) ∫₀^{2π} e^{ax} cos(nx) dx。 -/
theorem I_eq_add_integral_cos (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    I a n = (1 - Real.exp (2 * π * a)) / n
      + a / n * ∫ x in (0)..(2 * π), Real.exp (a * x) * Real.cos (n * x) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hv : ∀ x : ℝ, HasDerivAt (fun x ↦ -(Real.cos (n * x) / n)) (Real.sin (n * x)) x := by
    intro x
    refine ((((hasDerivAt_id x).const_mul (n : ℝ)).cos).div_const (n : ℝ)).neg.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (fun x _ ↦ hasDerivAt_exp_mul a x) (fun x _ ↦ hv x)
    ((by fun_prop : Continuous fun x ↦ a * Real.exp (a * x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x ↦ Real.sin (n * x)).intervalIntegrable _ _)
  rw [I, h]
  have hint : (∫ x in (0)..(2 * π), a * Real.exp (a * x) * -(Real.cos (n * x) / n))
      = -(a / n) * ∫ x in (0)..(2 * π), Real.exp (a * x) * Real.cos (n * x) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    ring
  rw [hint, Real.cos_nat_mul_two_pi n]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero]
  rw [show a * (2 * π) = 2 * π * a by ring]
  ring

/-- (1) 2回目の部分積分：∫₀^{2π} e^{ax} cos(nx) dx = -(a/n) I(a, n)。 -/
theorem integral_cos_eq (a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0)..(2 * π), Real.exp (a * x) * Real.cos (n * x) = -(a / n) * I a n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hv : ∀ x : ℝ, HasDerivAt (fun x ↦ Real.sin (n * x) / n) (Real.cos (n * x)) x := by
    intro x
    refine ((((hasDerivAt_id x).const_mul (n : ℝ)).sin).div_const (n : ℝ)).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π)
    (fun x _ ↦ hasDerivAt_exp_mul a x) (fun x _ ↦ hv x)
    ((by fun_prop : Continuous fun x ↦ a * Real.exp (a * x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x ↦ Real.cos (n * x)).intervalIntegrable _ _)
  rw [h, I, ← intervalIntegral.integral_const_mul, sin_nat_mul_two_pi n]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  rw [zero_sub, ← intervalIntegral.integral_neg]
  congr 1
  ext x
  ring

/-- (1) I(a, n) = n(1 - e^{2πa})/(a² + n²)。 -/
theorem part1 (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    I a n = n * (1 - Real.exp (2 * π * a)) / (a ^ 2 + n ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpos : a ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
  have h := I_eq_add_integral_cos a hn
  rw [integral_cos_eq a hn] at h
  -- h : I = (1 - e^{2πa})/n - (a/n)² I より (1 + a²/n²) I = (1 - e^{2πa})/n
  rw [eq_div_iff hpos]
  field_simp at h
  linear_combination h

/-- (2) a_n = log n/(2π) のとき e^{2π a_n} = e^{log n} = n。 -/
theorem exp_two_pi_mul_log_div {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (2 * π * (Real.log n / (2 * π))) = n := by
  rw [mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  exact Real.exp_log (by positivity)

/-- (2) (1) に代入して分子・分母を n² で割ると
I(a_n, n) = (1/n - 1)/(1 + (1/(4π²))(log n/n)²)。 -/
theorem I_log_eq {n : ℕ} (hn : 1 ≤ n) :
    I (Real.log n / (2 * π)) n
      = (1 / n - 1) / (1 + 1 / (4 * π ^ 2) * (Real.log n / n) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [part1 _ n hn, exp_two_pi_mul_log_div hn]
  field_simp
  ring

/-- 問題文で使ってよいとされる極限 lim_{n→∞} (log n)/n = 0。 -/
theorem tendsto_log_div_self :
    Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- (2) aₙ = log n/(2π) のとき，lim_{n→∞} I(aₙ, n) = -1。 -/
theorem part2 : Tendsto (fun n : ℕ ↦ I (Real.log n / (2 * π)) n) atTop (𝓝 (-1)) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) - 1) / (1 + 1 / (4 * π ^ 2) * (Real.log n / n) ^ 2))
      atTop (𝓝 ((0 - 1) / (1 + 1 / (4 * π ^ 2) * 0 ^ 2))) :=
    (h1.sub_const 1).div (((tendsto_log_div_self.pow 2).const_mul _).const_add 1) (by norm_num)
  rw [show ((0 : ℝ) - 1) / (1 + 1 / (4 * π ^ 2) * 0 ^ 2) = -1 by norm_num] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (I_log_eq hn).symm

namespace Alt.Antiderivative

/-- e^{ax}{a sin(nx) - n cos(nx)}/(a² + n²) は e^{ax} sin(nx) の原始関数である
（微分して確かめる）。 -/
theorem hasDerivAt_primitive (a : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt
      (fun x ↦ Real.exp (a * x) * (a * Real.sin (n * x) - n * Real.cos (n * x)) / (a ^ 2 + n ^ 2))
      (Real.exp (a * x) * Real.sin (n * x)) x := by
  have hpos : a ^ 2 + (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hs := ((hasDerivAt_id x).const_mul (n : ℝ)).sin
  have hc := ((hasDerivAt_id x).const_mul (n : ℝ)).cos
  refine (((hasDerivAt_exp_mul a x).mul ((hs.const_mul a).sub (hc.const_mul (n : ℝ)))).div_const
    _).congr_deriv ?_
  simp only [id_eq, mul_one, Pi.sub_apply]
  field_simp
  ring

/-- (1) 別解（原始関数）：I(a, n) = n(1 - e^{2πa})/(a² + n²)。 -/
theorem part1 (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    I a n = n * (1 - Real.exp (2 * π * a)) / (a ^ 2 + n ^ 2) := by
  rw [I, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_primitive a hn x)
    ((by fun_prop : Continuous fun x ↦ Real.exp (a * x) * Real.sin (n * x)).intervalIntegrable
      _ _),
    sin_nat_mul_two_pi n, Real.cos_nat_mul_two_pi n]
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  rw [show a * (2 * π) = 2 * π * a by ring]
  ring

end Alt.Antiderivative

end NyushiMath.Hokkaido.Y2025.Science.Problem03
