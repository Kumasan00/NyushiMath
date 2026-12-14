module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem05

open Filter Topology

/-- 不等式 lim_{n→∞} ∫₀¹⁰⁰ x^k e^{-x} sin²(nx) dx > 10：極限が存在して，その値が 10 より大きい。 -/
def IneqHolds (k : ℕ) : Prop :=
  ∃ L, Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x) * Real.sin (n * x) ^ 2)
    atTop (𝓝 L) ∧ 10 < L

/-- 部分積分により，m > 0 のとき
|∫_a^b f(x) cos(mx) dx| ≤ (|f(a)| + |f(b)| + ∫_a^b |f'(x)| dx) / m。 -/
theorem abs_integral_mul_cos_le {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    |∫ x in a..b, f x * Real.cos (m * x)| ≤
      (|f a| + |f b| + ∫ x in a..b, |f' x|) / m := by
  have hv : ∀ x, HasDerivAt (fun x ↦ Real.sin (m * x) / m) (Real.cos (m * x)) x := by
    intro x
    convert (((hasDerivAt_id' x).const_mul m).sin).div_const m using 1
    field_simp
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hf x) (fun x _ ↦ hv x)
    (hf'.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x ↦ Real.cos (m * x)).intervalIntegrable _ _)]
  have hsin : ∀ c x, |c * (Real.sin (m * x) / m)| ≤ |c| / m := fun c x ↦ by
    rw [abs_mul, abs_div, abs_of_pos hm, mul_div_assoc']
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h₁ : |∫ x in a..b, f' x * (Real.sin (m * x) / m)| ≤ (∫ x in a..b, |f' x|) / m := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on hab ?_ ?_ fun x _ ↦ hsin _ _
    · exact (by fun_prop : Continuous fun x ↦ |f' x * (Real.sin (m * x) / m)|)
        |>.intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun x ↦ |f' x| / m).intervalIntegrable _ _
  have h₂ := abs_le.1 (hsin (f a) a)
  have h₃ := abs_le.1 (hsin (f b) b)
  have h₄ := abs_le.1 h₁
  rw [add_div, add_div, abs_le]
  constructor <;> linarith

/-- f が微分可能で f' が連続のとき，lim_{n→∞} ∫_a^b f(x) cos(2nx) dx = 0。 -/
theorem tendsto_integral_mul_cos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    Tendsto (fun n : ℕ ↦ ∫ x in a..b, f x * Real.cos (2 * n * x)) atTop (𝓝 0) := by
  set C := (|f a| + |f b| + ∫ x in a..b, |f' x|) / 2
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_eq_abs]
  refine (abs_integral_mul_cos_le hab (by positivity) hf hf').trans_eq ?_
  rw [div_div, mul_comm (2 : ℝ)]

/-- sin²(nx) = (1 - cos 2nx)/2 より，
∫_0^100 x^k e^{-x} sin²(nx) dx
  = (1/2)∫_0^100 x^k e^{-x} dx - (1/2)∫_0^100 x^k e^{-x} cos(2nx) dx。 -/
theorem integral_mul_sin_sq (k n : ℕ) :
    ∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x) * Real.sin (n * x) ^ 2 =
      (∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x)) / 2 -
        (∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x) * Real.cos (2 * n * x)) / 2 := by
  have : (fun x : ℝ ↦ x ^ k * Real.exp (-x) * Real.sin (n * x) ^ 2) =
      fun x ↦ x ^ k * Real.exp (-x) / 2 - x ^ k * Real.exp (-x) * Real.cos (2 * n * x) / 2 := by
    funext x
    rw [Real.sin_sq_eq_half_sub, ← mul_assoc]
    ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_div,
    intervalIntegral.integral_div]
  · exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ k * Real.exp (-x) / 2).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun x : ℝ ↦
      x ^ k * Real.exp (-x) * Real.cos (2 * n * x) / 2).intervalIntegrable _ _

/-- lim_{n→∞} ∫_0^100 x^k e^{-x} sin²(nx) dx = (1/2)∫_0^100 x^k e^{-x} dx。 -/
theorem tendsto_integral_mul_sin_sq (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x) * Real.sin (n * x) ^ 2)
      atTop (𝓝 ((∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x)) / 2)) := by
  simp_rw [integral_mul_sin_sq]
  have hf : ∀ x : ℝ, HasDerivAt (fun x ↦ x ^ k * Real.exp (-x))
      (k * x ^ (k - 1) * Real.exp (-x) + x ^ k * (Real.exp (-x) * -1)) x := fun x ↦
    (hasDerivAt_pow k x).mul (hasDerivAt_neg x).exp
  have := ((tendsto_integral_mul_cos (by norm_num : (0 : ℝ) ≤ 100) hf
    (by fun_prop)).div_const 2).const_sub ((∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x)) / 2)
  simpa using this

/-- ∫_0^100 e^{-x} dx = 1 - e^{-100}。 -/
theorem integral_exp_neg : ∫ x in (0 : ℝ)..100, Real.exp (-x) = 1 - Real.exp (-100) := by
  rw [intervalIntegral.integral_comp_neg (fun x ↦ Real.exp x), integral_exp]
  simp

/-- 部分積分により，b_{k+1} = -100^{k+1} e^{-100} + (k + 1) b_k（b_k = ∫_0^100 x^k e^{-x} dx）。 -/
theorem integral_pow_succ_mul_exp (k : ℕ) :
    ∫ x in (0 : ℝ)..100, x ^ (k + 1) * Real.exp (-x) =
      -100 ^ (k + 1) * Real.exp (-100) + (k + 1) * ∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x) := by
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 100,
      HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) ((k + 1) * x ^ k) x :=
    fun x _ ↦ by simpa using hasDerivAt_pow (k + 1) x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 100, HasDerivAt (fun x ↦ -Real.exp (-x)) (Real.exp (-x)) x :=
    fun x _ ↦ by
      convert ((hasDerivAt_neg x).exp).neg using 1
      ring
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by fun_prop : Continuous fun x : ℝ ↦ (k + 1) * x ^ k).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable _ _)]
  have : (fun x : ℝ ↦ (k + 1) * x ^ k * -Real.exp (-x)) =
      fun x ↦ -((k + 1) * (x ^ k * Real.exp (-x))) := by
    funext x
    ring
  rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  simp

/-- b_k = ∫_0^100 x^k e^{-x} dx ≤ k!。 -/
theorem integral_pow_mul_exp_le (k : ℕ) :
    ∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x) ≤ k.factorial := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, integral_exp_neg, Nat.factorial_zero, Nat.cast_one]
    linarith [Real.exp_pos (-100)]
  | succ k ih =>
    rw [integral_pow_succ_mul_exp, Nat.factorial_succ]
    push_cast
    have : 0 < (100 : ℝ) ^ (k + 1) * Real.exp (-100) := by positivity
    nlinarith

/-- b_4 = 24 - e^{-100}(100⁴ + 4·100³ + 12·100² + 24·100 + 24)。 -/
theorem integral_pow_four_mul_exp :
    ∫ x in (0 : ℝ)..100, x ^ 4 * Real.exp (-x) =
      24 - Real.exp (-100) * (100 ^ 4 + 4 * 100 ^ 3 + 12 * 100 ^ 2 + 24 * 100 + 24) := by
  rw [integral_pow_succ_mul_exp, integral_pow_succ_mul_exp, integral_pow_succ_mul_exp,
    integral_pow_succ_mul_exp]
  simp only [pow_zero, one_mul, integral_exp_neg]
  push_cast
  ring

/-- e > 2 より，b_4 > 20。 -/
theorem integral_pow_four_mul_exp_gt : 20 < ∫ x in (0 : ℝ)..100, x ^ 4 * Real.exp (-x) := by
  have he : (2 : ℝ) ^ 100 < Real.exp 100 := by
    rw [show (100 : ℝ) = (100 : ℕ) by norm_num, ← Real.exp_one_pow]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
  rw [integral_pow_four_mul_exp, Real.exp_neg]
  have hpos := Real.exp_pos 100
  have : (Real.exp 100)⁻¹ * (100 ^ 4 + 4 * 100 ^ 3 + 12 * 100 ^ 2 + 24 * 100 + 24) < 4 := by
    rw [inv_mul_lt_iff₀ hpos]
    linarith
  linarith

/-- 不等式をみたす最小の正の整数 k は 4 である。 -/
theorem main : IsLeast {k : ℕ | 0 < k ∧ IneqHolds k} 4 := by
  refine ⟨⟨by norm_num, _, tendsto_integral_mul_sin_sq 4, ?_⟩, ?_⟩
  · linarith [integral_pow_four_mul_exp_gt]
  rintro k ⟨hk, L, hL, h10⟩
  by_contra! h
  have hL' := tendsto_nhds_unique hL (tendsto_integral_mul_sin_sq k)
  have hfac : (k.factorial : ℝ) ≤ 6 := by
    interval_cases k <;> norm_num [Nat.factorial]
  linarith [integral_pow_mul_exp_le k]

namespace Alt.RiemannLebesgue

open MeasureTheory

/-- Riemann–Lebesgue の補題により，f が [a, b] で積分可能なとき，
lim_{n→∞} ∫_a^b f(x) cos(2nx) dx = 0。
f に [a, b] の指示関数をかけた g の Fourier 変換 ∫ e^{-2πitx} g(x) dx が t → ∞ で 0 に収束することを，
t = n/π として実部に適用する。 -/
theorem tendsto_integral_mul_cos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) :
    Tendsto (fun n : ℕ ↦ ∫ x in a..b, f x * Real.cos (2 * n * x)) atTop (𝓝 0) := by
  set g : ℝ → ℂ := (Set.Ioc a b).indicator fun x ↦ (f x : ℂ)
  have hg : Integrable g :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf).ofReal.integrable_indicator
      measurableSet_Ioc
  have hw : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.pi) atTop (cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop.atTop_div_const Real.pi_pos).mono_right atTop_le_cocompact
  have h := (Complex.continuous_re.tendsto 0).comp
    ((Real.tendsto_integral_exp_smul_cocompact g).comp hw)
  rw [Complex.zero_re] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Circle.smul_def, smul_eq_mul]
  have hc : Continuous fun v : ℝ ↦ (Real.fourierChar (-(v * (n / Real.pi))) : ℂ) := by fun_prop
  rw [← RCLike.re_eq_complex_re, ← integral_re (hg.bdd_mul (c := 1) hc.aestronglyMeasurable
    (ae_of_all _ fun v ↦ by simp)), intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  funext v
  by_cases hv : v ∈ Set.Ioc a b
  · have harg : 2 * Real.pi * -(v * (n / Real.pi)) = -(2 * n * v) := by
      field_simp
    simp only [g, Set.indicator_of_mem hv, Real.fourierChar_apply, harg]
    rw [RCLike.re_eq_complex_re, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      mul_comm]
  · simp [g, hv]

/-- lim_{n→∞} ∫_0^100 x^k e^{-x} sin²(nx) dx = (1/2)∫_0^100 x^k e^{-x} dx
（cos(2nx) の項を Riemann–Lebesgue の補題で 0 に収束させる）。 -/
theorem tendsto_integral_mul_sin_sq (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x) * Real.sin (n * x) ^ 2)
      atTop (𝓝 ((∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x)) / 2)) := by
  simp_rw [integral_mul_sin_sq]
  have := ((tendsto_integral_mul_cos (by norm_num : (0 : ℝ) ≤ 100)
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ k * Real.exp (-x)).intervalIntegrable _ _)).div_const
      2).const_sub ((∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x)) / 2)
  simpa using this

/-- 別解（Riemann–Lebesgue の補題）：不等式をみたす最小の正の整数 k は 4 である。 -/
theorem main : IsLeast {k : ℕ | 0 < k ∧ IneqHolds k} 4 := by
  refine ⟨⟨by norm_num, _, tendsto_integral_mul_sin_sq 4, ?_⟩, ?_⟩
  · linarith [integral_pow_four_mul_exp_gt]
  rintro k ⟨hk, L, hL, h10⟩
  by_contra! h
  have hL' := tendsto_nhds_unique hL (tendsto_integral_mul_sin_sq k)
  have hfac : (k.factorial : ℝ) ≤ 6 := by
    interval_cases k <;> norm_num [Nat.factorial]
  linarith [integral_pow_mul_exp_le k]

end Alt.RiemannLebesgue

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem05
