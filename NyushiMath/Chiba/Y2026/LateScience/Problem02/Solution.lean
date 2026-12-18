module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem02/README.md)

実数係数の多項式 f(x) は `ℝ[X]` の元とし，x についての等式はすべての実数 x で成り立つ等式として
書く。
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem02

open Polynomial

/-- 条件：ある実数 r に対し，f(x)² = 4∫₀ˣ t f(t) dt + rx + 1 を満たす。 -/
def Cond (f : ℝ[X]) : Prop :=
  ∃ r : ℝ, ∀ x : ℝ, f.eval x ^ 2 = 4 * (∫ t in (0 : ℝ)..x, t * f.eval t) + r * x + 1

/-- f(t) = Σ aᵢtⁱ のとき，項別に積分して ∫₀ˣ t f(t) dt = Σ aᵢ x^(i+2)/(i+2)。 -/
theorem integral_mul_eval (f : ℝ[X]) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t * f.eval t =
      ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i / (i + 2) * x ^ (i + 2) := by
  have h (t : ℝ) :
      t * f.eval t = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * t ^ (i + 1) := by
    rw [eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (by fun_prop : Continuous fun t : ℝ ↦ f.coeff i * t ^ (i + 1)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℝ) + 2 ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
  push_cast
  field_simp
  ring

/-- 等式の両辺の x^(k+2) の係数を比較すると，f(x)² の x^(k+2) の係数は 4aₖ/(k+2)
（aₖ は f(x) の xᵏ の係数）。 -/
theorem coeff_sq_add_two {f : ℝ[X]} {r : ℝ}
    (h : ∀ x : ℝ, f.eval x ^ 2 = 4 * (∫ t in (0 : ℝ)..x, t * f.eval t) + r * x + 1) (k : ℕ) :
    (f ^ 2).coeff (k + 2) = 4 * f.coeff k / (k + 2) := by
  have hp : f ^ 2 = C 4 * ∑ i ∈ Finset.range (f.natDegree + 1),
      C (f.coeff i / (i + 2)) * X ^ (i + 2) + C r * X + 1 := by
    refine Polynomial.funext fun x ↦ ?_
    rw [eval_pow, h x, integral_mul_eval]
    simp [eval_finsetSum]
  rw [hp]
  simp only [coeff_add, coeff_C_mul, finsetSum_coeff, coeff_X_pow, coeff_X, coeff_one,
    Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    Order.lt_add_one_iff, Nat.reduceEqDiff, ↓reduceIte, add_zero, Nat.add_eq_zero_iff,
    OfNat.ofNat_ne_zero, and_false]
  split_ifs with hk
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_div]

/-- 両辺の次数を比較すると，f(x) は2次式（f(x) が n 次なら左辺は 2n 次，右辺は n + 2 次）。 -/
theorem natDegree_eq_two {f : ℝ[X]} {r : ℝ}
    (h : ∀ x : ℝ, f.eval x ^ 2 = 4 * (∫ t in (0 : ℝ)..x, t * f.eval t) + r * x + 1) :
    f.natDegree = 2 := by
  have h0 : f ≠ 0 := by
    rintro rfl
    have := h 0
    simp at this
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h0
  have hdeg : (f ^ 2).natDegree = 2 * f.natDegree := natDegree_pow f 2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- n ≤ 1 のとき，x^(n+2) の係数は左辺が 0，右辺が 4aₙ/(n + 2) ≠ 0
    have h1 := coeff_sq_add_two h f.natDegree
    have hn : (f.natDegree : ℝ) + 2 ≠ 0 := by positivity
    rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_natDegree, eq_div_iff hn, zero_mul] at h1
    exact ha (by linarith)
  · -- n ≥ 3 のとき，x^(2n) の係数は左辺が aₙ² ≠ 0，右辺が 0
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ 2 * f.natDegree by omega)
    have h1 := coeff_sq_add_two h k
    rw [← hk, ← hdeg, coeff_natDegree, leadingCoeff_pow,
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_div] at h1
    exact ha ((pow_eq_zero_iff two_ne_zero).1 h1)

/-- 2次式 f は f(x) = ax² + bx + c（a = f の x² の係数，b = x の係数，c = 定数項）と書ける。 -/
theorem eval_eq_of_natDegree_eq_two {f : ℝ[X]} (hf : f.natDegree = 2) (x : ℝ) :
    f.eval x = f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
  rw [eval_eq_sum_range, hf]
  simp [Finset.sum_range_succ]
  ring

/-- f(x) = ax² + bx + c のとき，∫₀ˣ t f(t) dt = ax⁴/4 + bx³/3 + cx²/2。 -/
theorem integral_of_natDegree_eq_two {f : ℝ[X]} (hf : f.natDegree = 2) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t * f.eval t =
      f.coeff 2 / 4 * x ^ 4 + f.coeff 1 / 3 * x ^ 3 + f.coeff 0 / 2 * x ^ 2 := by
  rw [integral_mul_eval, hf]
  simp [Finset.sum_range_succ]
  ring

/-- 4次以下の多項式が恒等的に 0 ならば，係数はすべて 0（係数比較）。 -/
theorem coeffs_eq_zero_of_forall {A₄ A₃ A₂ A₁ A₀ : ℝ}
    (h : ∀ x : ℝ, A₄ * x ^ 4 + A₃ * x ^ 3 + A₂ * x ^ 2 + A₁ * x + A₀ = 0) :
    A₄ = 0 ∧ A₃ = 0 ∧ A₂ = 0 ∧ A₁ = 0 ∧ A₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  norm_num at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- 恒等式 (ax² + bx + c)² = ax⁴ + (4b/3)x³ + 2cx² + rx + 1 の係数比較から，a ≠ 0 ならば
a = 1，b = 0，c² = 1。 -/
theorem coeffs_of_identity {a b c r : ℝ} (ha : a ≠ 0)
    (h : ∀ x : ℝ, (a * x ^ 2 + b * x + c) ^ 2 =
      a * x ^ 4 + 4 * b / 3 * x ^ 3 + 2 * c * x ^ 2 + r * x + 1) :
    a = 1 ∧ b = 0 ∧ c ^ 2 = 1 := by
  obtain ⟨h₄, h₃, -, -, h₀⟩ := coeffs_eq_zero_of_forall
    (A₄ := a ^ 2 - a) (A₃ := 2 * a * b - 4 * b / 3) (A₂ := b ^ 2 + 2 * a * c - 2 * c)
    (A₁ := 2 * b * c - r) (A₀ := c ^ 2 - 1) (fun x ↦ by linear_combination h x)
  have ha₁ : a = 1 := by
    have h' : a * (a - 1) = 0 := by linear_combination h₄
    linarith [(mul_eq_zero.1 h').resolve_left ha]
  subst ha₁
  exact ⟨rfl, by linarith, by linarith⟩

/-- 条件を満たす f(x) は x² + 1 か x² - 1 に限る。 -/
theorem eq_of_cond {f : ℝ[X]} (h : Cond f) : f = X ^ 2 + 1 ∨ f = X ^ 2 - 1 := by
  obtain ⟨r, h⟩ := h
  have hdeg := natDegree_eq_two h
  have hf := eval_eq_of_natDegree_eq_two hdeg
  have ha : f.coeff 2 ≠ 0 := by
    rw [← hdeg]
    exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 1) (by omega))
  obtain ⟨ha, hb, hc⟩ := coeffs_of_identity (r := r) ha (fun x ↦ by
    rw [← hf, h x, integral_of_natDegree_eq_two hdeg]
    ring)
  have hc' : (f.coeff 0 - 1) * (f.coeff 0 + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.1 hc' with hc' | hc'
  · left
    refine Polynomial.funext fun x ↦ ?_
    rw [hf, ha, hb, sub_eq_zero.1 hc']
    simp
  · right
    refine Polynomial.funext fun x ↦ ?_
    rw [hf, ha, hb, eq_neg_of_add_eq_zero_left hc']
    simp
    ring

/-- f(x) = x² + 1 は r = 0 で条件を満たす。 -/
theorem cond_sq_add_one : Cond (X ^ 2 + 1) := by
  refine ⟨0, fun x ↦ ?_⟩
  rw [integral_of_natDegree_eq_two (by compute_degree!)]
  simp [coeff_X_pow, coeff_one]
  ring

/-- f(x) = x² - 1 は r = 0 で条件を満たす。 -/
theorem cond_sq_sub_one : Cond (X ^ 2 - 1) := by
  refine ⟨0, fun x ↦ ?_⟩
  rw [integral_of_natDegree_eq_two (by compute_degree!)]
  simp [coeff_X_pow, coeff_one]
  ring

/-- 条件を満たす f(x) は x² + 1 と x² - 1 である。 -/
theorem main (f : ℝ[X]) : Cond f ↔ f = X ^ 2 + 1 ∨ f = X ^ 2 - 1 := by
  constructor
  · exact eq_of_cond
  · rintro (rfl | rfl)
    · exact cond_sq_add_one
    · exact cond_sq_sub_one

namespace Alt.Derivative

/-- 等式の両辺を x で微分すると，2f(x)f'(x) = 4xf(x) + r。 -/
theorem two_mul_mul_derivative {f : ℝ[X]} {r : ℝ}
    (h : ∀ x : ℝ, f.eval x ^ 2 = 4 * (∫ t in (0 : ℝ)..x, t * f.eval t) + r * x + 1) :
    2 * f * derivative f = 4 * X * f + C r := by
  refine Polynomial.funext fun x ↦ ?_
  have hl : HasDerivAt (fun x ↦ f.eval x ^ 2) (2 * f.eval x * (derivative f).eval x) x := by
    simpa using (f.hasDerivAt x).fun_pow 2
  have hc : Continuous fun t : ℝ ↦ t * f.eval t := by fun_prop
  have hr : HasDerivAt (fun x ↦ 4 * (∫ t in (0 : ℝ)..x, t * f.eval t) + r * x + 1)
      (4 * (x * f.eval x) + r) x := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    simpa using ((h1.const_mul 4).add ((hasDerivAt_id x).const_mul r)).add_const 1
  have := hl.unique (by rw [funext h]; exact hr)
  simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_C]
  linarith

/-- x = 0 とすると f(0)² = 1。 -/
theorem eval_zero_sq {f : ℝ[X]} {r : ℝ}
    (h : ∀ x : ℝ, f.eval x ^ 2 = 4 * (∫ t in (0 : ℝ)..x, t * f.eval t) + r * x + 1) :
    f.eval 0 ^ 2 = 1 := by
  simpa using h 0

/-- f(x)(2f'(x) - 4x) = r の右辺は定数だから，次数を比べて f'(x) = 2x。 -/
theorem derivative_eq {f : ℝ[X]} {r : ℝ}
    (h : ∀ x : ℝ, f.eval x ^ 2 = 4 * (∫ t in (0 : ℝ)..x, t * f.eval t) + r * x + 1) :
    derivative f = 2 * X := by
  have hfac : f * (2 * derivative f - 4 * X) = C r := by
    linear_combination two_mul_mul_derivative h
  have hf0 : f ≠ 0 := by
    rintro rfl
    simpa using eval_zero_sq h
  by_contra hne
  have hq : 2 * derivative f - 4 * X ≠ 0 := by
    intro hq
    have h2 : (2 : ℝ[X]) * (derivative f - 2 * X) = 0 := by linear_combination hq
    exact hne (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero))
  -- f(x) と 2f'(x) - 4x の次数の和が 0 だから，f(x) は定数
  have hdeg : f.natDegree + (2 * derivative f - 4 * X).natDegree = 0 := by
    rw [← natDegree_mul hf0 hq, hfac, natDegree_C]
  -- すると f'(x) = 0 で，2f'(x) - 4x = -4x は1次式となり矛盾
  have hder : derivative f = 0 := by
    rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0), derivative_C]
  have h1 : (2 * derivative f - 4 * X).natDegree = 1 := by
    rw [hder]
    compute_degree!
  omega

/-- f'(x) = 2x ならば f(x) = x² + c（c は定数項）。 -/
theorem eq_sq_add_C {f : ℝ[X]} (hd : derivative f = 2 * X) : f = X ^ 2 + C (f.coeff 0) := by
  have h0 : derivative (f - X ^ 2) = 0 := by
    rw [derivative_sub, hd, derivative_X_sq]
    exact sub_self _
  have := eq_C_of_natDegree_eq_zero (derivative_eq_zero.1 h0)
  simp only [coeff_sub, coeff_X_pow] at this
  simp at this
  linear_combination this

/-- 条件を満たす f(x) は x² + 1 か x² - 1 に限る。 -/
theorem eq_of_cond {f : ℝ[X]} (h : Cond f) : f = X ^ 2 + 1 ∨ f = X ^ 2 - 1 := by
  obtain ⟨r, h⟩ := h
  have hf := eq_sq_add_C (derivative_eq h)
  have hc := eval_zero_sq h
  rw [← coeff_zero_eq_eval_zero] at hc
  have hc' : (f.coeff 0 - 1) * (f.coeff 0 + 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.1 hc' with hc' | hc'
  · left
    rw [hf, sub_eq_zero.1 hc']
    simp
  · right
    rw [hf, eq_neg_of_add_eq_zero_left hc']
    simp
    ring

/-- 別解（微分）：条件を満たす f(x) は x² + 1 と x² - 1 である。 -/
theorem main (f : ℝ[X]) : Cond f ↔ f = X ^ 2 + 1 ∨ f = X ^ 2 - 1 := by
  constructor
  · exact eq_of_cond
  · rintro (rfl | rfl)
    · exact cond_sq_add_one
    · exact cond_sq_sub_one

end Alt.Derivative

end NyushiMath.Chiba.Y2026.LateScience.Problem02
