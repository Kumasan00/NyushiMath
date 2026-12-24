module

public import Mathlib

/-!
# 和の公式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- Σk = n(n + 1)/2，Σk² = n(n + 1)(2n + 1)/6，Σk³ = {n(n + 1)/2}²（k = 1, …, n）。
  Mathlib の `Finset.sum_range_id` は 0 から n - 1 までの自然数の和で，2乗・3乗の和の閉じた形はない。
- 等差数列の和：初項 a，公差 d の等差数列の初項から第 n 項までの和は n{2a + (n - 1)d}/2。
- 連続する整数の積の和：Σk(k + 1) = n(n + 1)(n + 2)/3，一般に連続する m 個の整数の積の和
  Σk(k + 1)…(k + m - 1) = n(n + 1)…(n + m)/(m + 1)。Mathlib の `Nat.sum_Icc_choose` は二項係数の形。
- 部分分数分解による和：Σ1/(k(k + 1)) = 1 - 1/(n + 1)。
- 等差数列と等比数列の積の和（S - xS を計算する和）：x ≠ 1 のとき
  Σ_{k=0}^{n-1} (a + dk)xᵏ = {a - (a + (n - 1)d)xⁿ}/(1 - x) + d(x - xⁿ)/(1 - x)²。
  Mathlib の `geom_sum_eq` は等比数列の和。

値は標数 0 の体 K（ℚ，ℝ，ℂ など）でとる（等差数列と等比数列の積の和は，標数によらない）。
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

/-- 連続する整数の積の和：連続する m 個の整数の積 k(k + 1)…(k + m - 1) の和は
Σ_{k=1}^n k(k + 1)…(k + m - 1) = n(n + 1)…(n + m)/(m + 1)。 -/
theorem sum_Icc_prod_add (m n : ℕ) :
    ∑ k ∈ Icc 1 n, ∏ i ∈ range m, ((k : K) + i) =
      (∏ i ∈ range (m + 1), ((n : K) + i)) / (m + 1) := by
  have hm : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  induction n with
  | zero => simp [prod_range_succ']
  | succ n ih =>
    -- n(n + 1)…(n + m) + (m + 1)(n + 1)…(n + m) = (n + 1)…(n + m)(n + m + 1)。
    have h (i : ℕ) : (n : K) + ((i + 1 : ℕ) : K) = ((n + 1 : ℕ) : K) + i := by push_cast; ring
    rw [sum_Icc_succ_top (by omega), ih, prod_range_succ', prod_range_succ, prod_congr rfl
      fun i _ ↦ h i, div_add' _ _ _ hm]
    push_cast
    ring

/-- 連続する2整数の積の和：Σ_{k=1}^n k(k + 1) = n(n + 1)(n + 2)/3。
`sum_Icc_prod_add` で m = 2 の場合。 -/
theorem sum_Icc_mul_succ (n : ℕ) :
    ∑ k ∈ Icc 1 n, (k : K) * (k + 1) = n * (n + 1) * (n + 2) / 3 := by
  have h := sum_Icc_prod_add (K := K) 2 n
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, add_zero, Nat.cast_one,
    Nat.cast_ofNat] at h
  rw [h]
  norm_num

/-- 部分分数分解による和：1/(k(k + 1)) = 1/k - 1/(k + 1) から
Σ_{k=1}^n 1/(k(k + 1)) = 1 - 1/(n + 1)。 -/
theorem sum_Icc_one_div_mul_succ (n : ℕ) :
    ∑ k ∈ Icc 1 n, 1 / ((k : K) * (k + 1)) = 1 - 1 / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h₂ : (n : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := K) (n + 1)
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

omit [CharZero K] in
/-- 等差数列と等比数列の積の和：x ≠ 1 のとき，初項 a，公差 d の等差数列と公比 x の等比数列の積の和は
Σ_{k=0}^{n-1} (a + dk)xᵏ = {a - (a + (n - 1)d)xⁿ}/(1 - x) + d(x - xⁿ)/(1 - x)²。 -/
theorem sum_range_arith_mul_pow {x : K} (hx : x ≠ 1) (a d : K) (n : ℕ) :
    ∑ k ∈ range n, (a + d * k) * x ^ k =
      (a - (a + d * (n - 1)) * x ^ n) / (1 - x) + d * (x - x ^ n) / (1 - x) ^ 2 := by
  have h : 1 - x ≠ 0 := sub_ne_zero.2 hx.symm
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, pow_zero]
    field_simp
    ring
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    field_simp
    ring

omit [CharZero K] in
/-- 等差数列と等比数列の積の和：x ≠ 1 のとき
Σ_{k=0}^{n-1} (k + 1)xᵏ = (1 - xⁿ)/(1 - x)² - nxⁿ/(1 - x)。
`sum_range_arith_mul_pow` で a = d = 1 の場合。 -/
theorem sum_range_succ_mul_pow {x : K} (hx : x ≠ 1) (n : ℕ) :
    ∑ k ∈ range n, ((k : K) + 1) * x ^ k =
      (1 - x ^ n) / (1 - x) ^ 2 - n * x ^ n / (1 - x) := by
  have h : 1 - x ≠ 0 := sub_ne_zero.2 hx.symm
  rw [sum_congr rfl fun k _ ↦ by rw [add_comm, ← one_mul (k : K)],
    sum_range_arith_mul_pow hx 1 1 n]
  field_simp
  ring

end NyushiMath
