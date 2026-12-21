module

public import Mathlib

/-!
# 1 の冪根

1 の冪根による因数分解と，和が d の倍数になる列の個数を 1 の原始 d 乗根 ζ を使って求める方法
（数え上げは高校範囲外の手法。別解で使う）。

- 1 の原始 d 乗根 ζ について，Σ_{k=0}^{d-1} (ζᵏ)ᵃ は d ∣ a なら d，そうでなければ 0。
- 各回の結果 x に整数 f(x) を対応させる n 回の試行で，c + (f の値の和) が d で割り切れる結果の列の
  個数を N とすると，d·N = Σ_{k=0}^{d-1} (ζᵏ)ᶜ (Σ_x (ζᵏ)^{f(x)})ⁿ。
  c = 0（和が d の倍数），d = 2（ζ = -1），d = 3 の場合も置く。
- 1 の N 乗根による因数分解：ω が 1 の原始 N 乗根なら zᴺ - 1 = (z - 1)(z - ω)⋯(z - ω^{N-1})。
  Mathlib には多項式の等式 `X_pow_sub_C_eq_prod`・`IsPrimitiveRoot.X_pow_sub_one_eq_prod` はあるが，
  複素数 z での値の等式の形はない。

Mathlib には `IsPrimitiveRoot.pow_eq_one_iff_dvd`・`IsPrimitiveRoot.geom_sum_eq_zero` と
和の積の展開 `Finset.prod_univ_sum` があるが，これらを組み合わせた個数の形はない。
-/

@[expose] public section

namespace NyushiMath

open Finset

/-- 1 の原始 d 乗根の冪の和：ζ を 1 の原始 d 乗根とすると，Σ_{k=0}^{d-1} (ζᵏ)ᵃ は d ∣ a なら d，
そうでなければ 0（ζᵃ ≠ 1 なら等比数列の和 ((ζᵃ)ᵈ - 1)/(ζᵃ - 1) = 0）。 -/
theorem sum_pow_pow_eq_ite {K : Type*} [Field K] {ζ : K} {d : ℕ} (hζ : IsPrimitiveRoot ζ d)
    (a : ℕ) : ∑ k ∈ range d, (ζ ^ k) ^ a = if d ∣ a then (d : K) else 0 := by
  simp_rw [← pow_mul, mul_comm _ a, pow_mul]
  split_ifs with h
  · simp [(hζ.pow_eq_one_iff_dvd a).2 h]
  · have h1 : ζ ^ a ≠ 1 := fun h' ↦ h ((hζ.pow_eq_one_iff_dvd a).1 h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

/-- 1 の冪根による数え上げ：各回の結果 x : α に整数 f(x) を対応させる n 回の試行で，c + (f の値の和) が
d で割り切れる結果の列 ω の個数の d 倍は，Σ_{k=0}^{d-1} (ζᵏ)ᶜ (Σ_x (ζᵏ)^{f(x)})ⁿ（ζ は 1 の原始 d 乗根）。
（展開すると (Σ_x wᶠ⁽ˣ⁾)ⁿ = Σ_ω w^{f の値の和} で，k について先に足すと `sum_pow_pow_eq_ite` により
d で割り切れる列だけが d ずつ残る。） -/
theorem card_dvd_add_sum_eq {K α : Type*} [Field K] [Fintype α] {ζ : K} {d : ℕ}
    (hζ : IsPrimitiveRoot ζ d) (f : α → ℕ) (c n : ℕ) :
    (d : K) * #{ω : Fin n → α | d ∣ c + ∑ i, f (ω i)} =
      ∑ k ∈ range d, (ζ ^ k) ^ c * (∑ x, (ζ ^ k) ^ f x) ^ n := by
  have h : ∀ w : K, w ^ c * (∑ x, w ^ f x) ^ n = ∑ ω : Fin n → α, w ^ (c + ∑ i, f (ω i)) := by
    intro w
    rw [← Fin.prod_const n (∑ x, w ^ f x), Fintype.prod_sum, mul_sum]
    simp only [prod_pow_eq_pow_sum, pow_add]
  simp only [h]
  rw [sum_comm]
  simp only [sum_pow_pow_eq_ite hζ]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]

/-- 1 の冪根による数え上げ（和が d の倍数）：各回の結果 x : α に整数 f(x) を対応させる n 回の試行で，
f の値の和が d で割り切れる結果の列の個数の d 倍は Σ_{k=0}^{d-1} (Σ_x (ζᵏ)^{f(x)})ⁿ
（ζ は 1 の原始 d 乗根）。`card_dvd_add_sum_eq` で c = 0 の場合。 -/
theorem card_dvd_sum_eq {K α : Type*} [Field K] [Fintype α] {ζ : K} {d : ℕ}
    (hζ : IsPrimitiveRoot ζ d) (f : α → ℕ) (n : ℕ) :
    (d : K) * #{ω : Fin n → α | d ∣ ∑ i, f (ω i)} = ∑ k ∈ range d, (∑ x, (ζ ^ k) ^ f x) ^ n := by
  simpa using card_dvd_add_sum_eq hζ f 0 n

/-- 1 の 2 乗根 -1 による数え上げ：各回の結果 x : α に整数 f(x) を対応させる n 回の試行で，f の値の
和が偶数である結果の列の個数の 2 倍は |α|ⁿ + (Σ_x (-1)^{f(x)})ⁿ。`card_dvd_sum_eq` で d = 2，
ζ = -1 の場合。 -/
theorem card_two_dvd_sum_eq {K α : Type*} [Field K] [CharZero K] [Fintype α] (f : α → ℕ)
    (n : ℕ) :
    (2 : K) * #{ω : Fin n → α | 2 ∣ ∑ i, f (ω i)} =
      (Fintype.card α : K) ^ n + (∑ x, (-1 : K) ^ f x) ^ n := by
  have h := card_dvd_sum_eq (IsPrimitiveRoot.neg_one (R := K) 0 (by norm_num)) f n
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, one_pow, sum_const,
    card_univ, nsmul_eq_mul, mul_one, pow_one] at h
  exact_mod_cast h

/-- 1 の 3 乗根による数え上げ：各回の結果 x : α に整数 f(x) を対応させる n 回の試行で，f の値の和が
3 で割り切れる結果の列の個数の 3 倍は |α|ⁿ + (Σ_x ζ^{f(x)})ⁿ + (Σ_x (ζ²)^{f(x)})ⁿ（ζ は 1 の原始
3 乗根）。`card_dvd_sum_eq` で d = 3 の場合。 -/
theorem card_three_dvd_sum_eq {K α : Type*} [Field K] [Fintype α] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 3) (f : α → ℕ) (n : ℕ) :
    (3 : K) * #{ω : Fin n → α | 3 ∣ ∑ i, f (ω i)} =
      (Fintype.card α : K) ^ n + (∑ x, ζ ^ f x) ^ n + (∑ x, (ζ ^ 2) ^ f x) ^ n := by
  have h := card_dvd_sum_eq hζ f n
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, one_pow, sum_const,
    card_univ, nsmul_eq_mul, mul_one, pow_one] at h
  exact_mod_cast h

/-- 1 の N 乗根による因数分解：ω が 1 の原始 N 乗根（N ≥ 1）のとき，
zᴺ - 1 = (z - 1)(z - ω)(z - ω²)⋯(z - ω^{N-1})（1，ω，…，ω^{N-1} は zᴺ = 1 の N 個の解）。 -/
theorem pow_sub_one_eq_prod {N : ℕ} (hN : 0 < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N) (z : ℂ) :
    z ^ N - 1 = ∏ k ∈ Finset.range N, (z - ω ^ k) := by
  have h := congrArg (Polynomial.eval z) (X_pow_sub_C_eq_prod hω hN (one_pow N))
  simpa [Polynomial.eval_prod] using h

end NyushiMath
