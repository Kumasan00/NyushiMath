module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 奈良県立医科大学 2025年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2025/LateMedicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2025.LateMedicine.Problem01

open Filter Topology

/-- 関数 w(x) = sin πx（0 ≤ x ≤ 1）。 -/
noncomputable def w (x : ℝ) : ℝ := Real.sin (Real.pi * x)

/-- 数列 cₙ = ∫₀¹ xⁿ w(x) dx（n ≥ 0）。 -/
noncomputable def c (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ n * w x

/-- w は連続。 -/
theorem continuous_w : Continuous w := by
  unfold w
  fun_prop

/-- 0 ≤ x ≤ 1 で 0 ≤ w(x) ≤ 1。 -/
theorem w_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : w x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
    (mul_le_of_le_one_right Real.pi_pos.le hx.2), Real.sin_le_one _⟩

/-- 0 ≤ cₙ ≤ ∫₀¹ xⁿ dx = 1/(n + 1)。 -/
theorem c_mem_Icc (n : ℕ) : c n ∈ Set.Icc (0 : ℝ) (1 / (n + 1)) := by
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
      mul_nonneg (pow_nonneg hx.1 n) (w_mem_Icc hx).1
  · calc c n ≤ ∫ x in (0 : ℝ)..1, x ^ n :=
          intervalIntegral.integral_mono_on zero_le_one
            (((continuous_pow n).mul continuous_w).intervalIntegrable _ _)
            ((continuous_pow n).intervalIntegrable _ _)
            fun x hx ↦ mul_le_of_le_one_right (pow_nonneg hx.1 n) (w_mem_Icc hx).2
      _ = 1 / (n + 1) := by simp [integral_pow]

/-- (1) 極限値 lim cₙ は 0。 -/
theorem part1 : Tendsto c atTop (𝓝 0) :=
  -- 0 ≤ cₙ ≤ 1/(n + 1) → 0 ではさみうち
  squeeze_zero (fun n ↦ (c_mem_Icc n).1) (fun n ↦ (c_mem_Icc n).2)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- 1回目の部分積分：cₙ₊₁ = 1/π + ((n + 1)/π) ∫₀¹ xⁿ cos πx dx。 -/
theorem c_succ (n : ℕ) :
    c (n + 1) = 1 / Real.pi +
      (n + 1) / Real.pi * ∫ x in (0 : ℝ)..1, x ^ n * Real.cos (Real.pi * x) := by
  have hπ := Real.pi_ne_zero
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x : ℝ ↦ x ^ (n + 1)) (u' := fun x ↦ (n + 1) * x ^ n)
    (v := fun x ↦ -Real.cos (Real.pi * x) / Real.pi) (v' := w)
    (fun x _ ↦ by simpa using hasDerivAt_pow (n + 1) x)
    (fun x _ ↦ by
      convert ((((hasDerivAt_id' x).const_mul Real.pi).cos).neg.div_const Real.pi) using 1
      rw [w]
      field_simp)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) (continuous_w.intervalIntegrable _ _)
  have h' : ∫ x in (0 : ℝ)..1, (n + 1) * x ^ n * (-Real.cos (Real.pi * x) / Real.pi) =
      -((n + 1) / Real.pi * ∫ x in (0 : ℝ)..1, x ^ n * Real.cos (Real.pi * x)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1
    ext x
    ring
  rw [c, h, h', mul_one, Real.cos_pi, one_pow, zero_pow n.succ_ne_zero]
  ring

/-- 2回目の部分積分：∫₀¹ xⁿ⁺¹ cos πx dx = -((n + 1)/π) cₙ。 -/
theorem integral_pow_succ_mul_cos (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (n + 1) * Real.cos (Real.pi * x) = -((n + 1) / Real.pi * c n) := by
  have hπ := Real.pi_ne_zero
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun x : ℝ ↦ x ^ (n + 1)) (u' := fun x ↦ (n + 1) * x ^ n)
    (v := fun x ↦ Real.sin (Real.pi * x) / Real.pi) (v' := fun x ↦ Real.cos (Real.pi * x))
    (fun x _ ↦ by simpa using hasDerivAt_pow (n + 1) x)
    (fun x _ ↦ by
      convert ((((hasDerivAt_id' x).const_mul Real.pi).sin).div_const Real.pi) using 1
      field_simp)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have h' : ∫ x in (0 : ℝ)..1, (n + 1) * x ^ n * (Real.sin (Real.pi * x) / Real.pi) =
      (n + 1) / Real.pi * c n := by
    rw [c, ← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    rw [w]
    ring
  rw [h, h', mul_one, Real.sin_pi, zero_pow n.succ_ne_zero]
  ring

/-- (2) n ≥ 2 のとき cₙ = 1/π - (n(n - 1)/π²) cₙ₋₂。 -/
theorem part2 {n : ℕ} (hn : 2 ≤ n) :
    c n = 1 / Real.pi - n * (n - 1) / Real.pi ^ 2 * c (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, c_succ, integral_pow_succ_mul_cos]
  push_cast
  ring

/-- (2) の n を n + 2 にして分母を払うと，(n + 1)(n + 2)cₙ = π - π²cₙ₊₂。 -/
theorem mul_c_eq (n : ℕ) :
    ((n : ℝ) + 1) * (n + 2) * c n = Real.pi - Real.pi ^ 2 * c (n + 2) := by
  have hπ := Real.pi_ne_zero
  rw [part2 (Nat.le_add_left 2 n), Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- n²/((n + 1)(n + 2)) → 1。 -/
theorem tendsto_sq_div :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((n + 1) * (n + 2))) atTop (𝓝 1) := by
  have h := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul (tendsto_natCast_div_add_atTop (2 : ℝ))
  rw [mul_one] at h
  refine h.congr fun n ↦ ?_
  rw [div_mul_div_comm, sq]

/-- (3) 極限値 lim n²cₙ は π。 -/
theorem part3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * c n) atTop (𝓝 Real.pi) := by
  -- (1) より (n + 1)(n + 2)cₙ = π - π²cₙ₊₂ → π
  have h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (n + 2) * c n) atTop (𝓝 Real.pi) := by
    simp_rw [mul_c_eq]
    simpa using ((part1.comp (tendsto_add_atTop_nat 2)).const_mul (Real.pi ^ 2)).const_sub Real.pi
  have h' := tendsto_sq_div.mul h
  rw [one_mul] at h'
  refine h'.congr fun n ↦ ?_
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

namespace Alt.DominatedConvergence

/-- (1) 別解（優収束定理）：極限値 lim cₙ は 0。 -/
theorem part1 : Tendsto c atTop (𝓝 0) := by
  -- 0 < x ≤ 1 で |xⁿw(x)| ≤ 1，xⁿw(x) → 0（x = 1 では w(1) = 0）
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (l := atTop)
    (F := fun (n : ℕ) x ↦ x ^ n * w x) (f := fun _ ↦ 0) (fun _ ↦ 1)
    (.of_forall fun n ↦ ((continuous_pow n).mul continuous_w).aestronglyMeasurable)
    (.of_forall fun n ↦ .of_forall fun x hx ↦ ?_) intervalIntegrable_const
    (.of_forall fun x hx ↦ ?_)
  · rw [intervalIntegral.integral_zero] at h
    exact h
  · rw [Set.uIoc_of_le zero_le_one] at hx
    have hw := w_mem_Icc ⟨hx.1.le, hx.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1.le n) hw.1)]
    exact (mul_le_of_le_one_right (pow_nonneg hx.1.le n) hw.2).trans (pow_le_one₀ hx.1.le hx.2)
  · rw [Set.uIoc_of_le zero_le_one] at hx
    rcases hx.2.lt_or_eq with hx1 | rfl
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx1).mul_const (w x)
    · simp [w]

end Alt.DominatedConvergence

namespace Alt.Squeeze

/-- 0 ≤ x ≤ 1 で π(1 - x) - π³(1 - x)³/6 ≤ w(x) ≤ π(1 - x)
（w(x) = sin π(1 - x) と，t ≥ 0 での t - t³/6 ≤ sin t ≤ t による）。 -/
theorem w_bounds {x : ℝ} (hx : x ≤ 1) :
    Real.pi * (1 - x) - Real.pi ^ 3 / 6 * (1 - x) ^ 3 ≤ w x ∧ w x ≤ Real.pi * (1 - x) := by
  have ht : 0 ≤ Real.pi * (1 - x) := mul_nonneg Real.pi_pos.le (sub_nonneg.2 hx)
  have hw : w x = Real.sin (Real.pi * (1 - x)) := by
    rw [w, ← Real.sin_pi_sub]
    ring_nf
  rw [hw]
  refine ⟨?_, Real.sin_le ht⟩
  calc _ = Real.pi * (1 - x) - (Real.pi * (1 - x)) ^ 3 / 6 := by ring
    _ ≤ _ := Real.sin_ge_sub_cube ht

/-- ∫₀¹ xⁿ(1 - x) dx = 1/((n + 1)(n + 2))。 -/
theorem integral_pow_mul_one_sub (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) = 1 / ((n + 1) * (n + 2)) := by
  have h := NyushiMath.integral_sub_pow_mul_sub_pow 0 1 n 1
  simp only [sub_zero, pow_one, one_pow, mul_one, Nat.factorial_one, Nat.cast_one] at h
  rw [h, Nat.factorial_succ, Nat.factorial_succ]
  have := Nat.cast_ne_zero (R := ℝ).2 n.factorial_ne_zero
  push_cast
  field_simp
  ring

/-- ∫₀¹ xⁿ(1 - x)³ dx = 6/((n + 1)(n + 2)(n + 3)(n + 4))。 -/
theorem integral_pow_mul_one_sub_cube (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ 3 =
      6 / (((n : ℝ) + 1) * (n + 2) * (n + 3) * (n + 4)) := by
  have h := NyushiMath.integral_sub_pow_mul_sub_pow 0 1 n 3
  simp only [sub_zero, one_pow, mul_one] at h
  rw [h, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have := Nat.cast_ne_zero (R := ℝ).2 n.factorial_ne_zero
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring

/-- cₙ ≤ π/((n + 1)(n + 2))。 -/
theorem c_le (n : ℕ) : c n ≤ Real.pi * (1 / ((n + 1) * (n + 2))) := by
  rw [← integral_pow_mul_one_sub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((continuous_pow n).mul continuous_w).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x hx ↦ ?_
  calc x ^ n * w x ≤ x ^ n * (Real.pi * (1 - x)) :=
        mul_le_mul_of_nonneg_left (w_bounds hx.2).2 (pow_nonneg hx.1 n)
    _ = _ := by ring

/-- cₙ ≥ π/((n + 1)(n + 2)) - π³/((n + 1)(n + 2)(n + 3)(n + 4))。 -/
theorem le_c (n : ℕ) :
    Real.pi * (1 / ((n + 1) * (n + 2))) -
      Real.pi ^ 3 / 6 * (6 / ((n + 1) * (n + 2) * (n + 3) * (n + 4))) ≤ c n := by
  rw [← integral_pow_mul_one_sub, ← integral_pow_mul_one_sub_cube,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (((continuous_pow n).mul continuous_w).intervalIntegrable _ _) fun x hx ↦ ?_
  calc _ = x ^ n * (Real.pi * (1 - x) - Real.pi ^ 3 / 6 * (1 - x) ^ 3) := by ring
    _ ≤ x ^ n * w x := mul_le_mul_of_nonneg_left (w_bounds hx.2).1 (pow_nonneg hx.1 n)

/-- (3) 別解（漸化式を使わず，sin t を t と t - t³/6 ではさむ）：極限値 lim n²cₙ は π。 -/
theorem part3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * c n) atTop (𝓝 Real.pi) := by
  have hinv (a : ℝ) : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hU := tendsto_sq_div.const_mul Real.pi
  have hL := hU.sub
    (((tendsto_sq_div.mul (hinv 3)).mul (hinv 4)).const_mul (Real.pi ^ 3))
  simp only [mul_one, mul_zero, sub_zero] at hU hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hU (fun n ↦ ?_) fun n ↦ ?_
  · calc _ = (n : ℝ) ^ 2 * (Real.pi * (1 / ((n + 1) * (n + 2))) -
          Real.pi ^ 3 / 6 * (6 / ((n + 1) * (n + 2) * (n + 3) * (n + 4)))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_c n) (sq_nonneg _)
  · calc (n : ℝ) ^ 2 * c n ≤ (n : ℝ) ^ 2 * (Real.pi * (1 / ((n + 1) * (n + 2)))) :=
          mul_le_mul_of_nonneg_left (c_le n) (sq_nonneg _)
      _ = _ := by ring

end Alt.Squeeze

end NyushiMath.NaraMed.Y2025.LateMedicine.Problem01
