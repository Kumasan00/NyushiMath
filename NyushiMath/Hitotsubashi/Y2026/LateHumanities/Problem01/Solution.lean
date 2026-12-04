module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem01

/-- 式 (√(3m) + √(3n - 1)) / (√(3m) - √(3n - 1))。 -/
noncomputable def expr (m n : ℕ) : ℝ :=
  (√(3 * m) + √(3 * n - 1)) / (√(3 * m) - √(3 * n - 1))

/-- 分母は 0 にならない：3m と 3n - 1 は 3 で割った余りが異なるので √(3m) ≠ √(3n - 1)。 -/
theorem denom_ne_zero {m n : ℕ} (hn : 0 < n) : √(3 * m) - √(3 * n - 1 : ℝ) ≠ 0 := by
  intro h
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := congrArg (· ^ 2) (sub_eq_zero.1 h)
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)] at h2
  have h3 : ((3 * m : ℤ) : ℝ) = ((3 * n - 1 : ℤ) : ℝ) := by push_cast; exact h2
  have := Int.cast_injective h3
  omega

/-- 式の値を k とおいて分母を払い平方すると 3m(k - 1)² = (3n - 1)(k + 1)²。 -/
theorem sq_eq_of_expr_eq {m n : ℕ} {k : ℤ} (hn : 0 < n) (h : expr m n = k) :
    3 * m * (k - 1) ^ 2 = (3 * n - 1) * (k + 1) ^ 2 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := denom_ne_zero (m := m) hn
  rw [expr, div_eq_iff hd] at h
  have h2 : (k - 1) * √(3 * m) = (k + 1) * √(3 * n - 1 : ℝ) := by linarith
  have h3 := congrArg (· ^ 2) h2
  simp only [mul_pow] at h3
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)] at h3
  have h4 : ((3 * m * (k - 1) ^ 2 : ℤ) : ℝ) = (((3 * n - 1) * (k + 1) ^ 2 : ℤ) : ℝ) := by
    push_cast; linarith
  exact Int.cast_injective h4

/-- 3m(k - 1)² = (3n - 1)(k + 1)² を 3 を法として見ると (k + 1)² ≡ 0 となり、k ≡ 2 (mod 3)。 -/
theorem emod_three_of_sq_eq {m n : ℕ} {k : ℤ}
    (h : 3 * m * (k - 1) ^ 2 = (3 * n - 1) * (k + 1) ^ 2) : k % 3 = 2 := by
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h'
  have h3 : (3 : ZMod 3) = 0 := rfl
  rw [h3] at h'
  have key : ((k : ZMod 3) + 1) ^ 2 = 0 := by linear_combination h'
  have hk : (k : ZMod 3) = 2 := by
    generalize (k : ZMod 3) = x at key
    revert x
    decide
  have := (ZMod.intCast_eq_intCast_iff' k 2 3).1 (by rw [hk]; rfl)
  simpa using this

/-- p, q を自然数として 3m = 2p², 3n - 1 = 2q² のとき、式の値は (p + q)/(p - q)。 -/
theorem expr_eq {m n p q : ℕ} (hm : (3 * m : ℝ) = 2 * p ^ 2) (hn : (3 * n - 1 : ℝ) = 2 * q ^ 2) :
    expr m n = (p + q) / (p - q) := by
  rw [expr, hm, hn, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), ← mul_add, ← mul_sub,
    mul_div_mul_left _ _ (by positivity)]

/-- 正の整数 m, n を用いて式の形に表される 1 以上 10 以下の整数は 2, 5, 8 である。 -/
theorem main (k : ℤ) :
    (1 ≤ k ∧ k ≤ 10 ∧ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ expr m n = k) ↔
      k ∈ ({2, 5, 8} : Set ℤ) := by
  constructor
  · rintro ⟨hk1, hk10, m, n, -, hn, h⟩
    have h3 := emod_three_of_sq_eq (sq_eq_of_expr_eq hn h)
    interval_cases k <;> simp_all
  · rintro (rfl | rfl | rfl)
    · refine ⟨by norm_num, by norm_num, 6, 1, by norm_num, by norm_num, ?_⟩
      rw [expr_eq (p := 3) (q := 1) (by norm_num) (by norm_num)]
      norm_num
    · refine ⟨by norm_num, by norm_num, 6, 3, by norm_num, by norm_num, ?_⟩
      rw [expr_eq (p := 3) (q := 2) (by norm_num) (by norm_num)]
      norm_num
    · refine ⟨by norm_num, by norm_num, 54, 33, by norm_num, by norm_num, ?_⟩
      rw [expr_eq (p := 9) (q := 7) (by norm_num) (by norm_num)]
      norm_num

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem01
