module

public import Mathlib

/-!
# 和の公式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- Σk = n(n + 1)/2，Σk² = n(n + 1)(2n + 1)/6，Σk³ = {n(n + 1)/2}²（k = 1, …, n）。
  Mathlib の `Finset.sum_range_id` は 0 から n - 1 までの自然数の和で，2乗・3乗の和の閉じた形はない。
-/

@[expose] public section

namespace NyushiMath

open Finset

/-- 和の公式：Σ_{k=1}^n k = n(n + 1)/2。 -/
theorem sum_Icc_id (n : ℕ) : ∑ k ∈ Icc 1 n, (k : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- 和の公式：Σ_{k=1}^n k² = n(n + 1)(2n + 1)/6。 -/
theorem sum_Icc_sq (n : ℕ) : ∑ k ∈ Icc 1 n, (k : ℝ) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- 和の公式：Σ_{k=1}^n k³ = {n(n + 1)/2}²。 -/
theorem sum_Icc_cube (n : ℕ) : ∑ k ∈ Icc 1 n, (k : ℝ) ^ 3 = (n * (n + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

end NyushiMath
