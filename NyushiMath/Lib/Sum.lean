module

public import Mathlib

/-!
# 和の公式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- Σk = n(n + 1)/2，Σk² = n(n + 1)(2n + 1)/6，Σk³ = {n(n + 1)/2}²（k = 1, …, n）。
  Mathlib の `Finset.sum_range_id` は 0 から n - 1 までの自然数の和で，2乗・3乗の和の閉じた形はない。
- 等差数列の和：初項 a，公差 d の等差数列の初項から第 n 項までの和は n{2a + (n - 1)d}/2。

値は標数 0 の体 K（ℚ，ℝ，ℂ など）でとる。
-/

@[expose] public section

namespace NyushiMath

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- 和の公式：Σ_{k=1}^n k = n(n + 1)/2。 -/
theorem sum_Icc_id (n : ℕ) : ∑ k ∈ Icc 1 n, (k : K) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- 和の公式：Σ_{k=1}^n k² = n(n + 1)(2n + 1)/6。 -/
theorem sum_Icc_sq (n : ℕ) : ∑ k ∈ Icc 1 n, (k : K) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- 和の公式：Σ_{k=1}^n k³ = {n(n + 1)/2}²。 -/
theorem sum_Icc_cube (n : ℕ) : ∑ k ∈ Icc 1 n, (k : K) ^ 3 = (n * (n + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- 等差数列の和：初項 a，公差 d の等差数列 a + (k - 1)d の初項から第 n 項までの和は
Σ_{k=1}^n {a + (k - 1)d} = n{2a + (n - 1)d}/2。 -/
theorem sum_Icc_arith (a d : K) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (a + ((k : K) - 1) * d) = n * (2 * a + ((n : K) - 1) * d) / 2 := by
  simp only [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_Icc_id, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  ring

end NyushiMath
