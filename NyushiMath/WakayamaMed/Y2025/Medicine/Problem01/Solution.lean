module

public import Mathlib
import NyushiMath.Lib.Divisors

/-!
# 和歌山県立医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2025/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2025.Medicine.Problem01

/-- f(n)：自然数 n の正の約数の総和。 -/
def f (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- 2ᵃ・5 の正の約数の総和は (1 + 2 + ⋯ + 2ᵃ)(1 + 5)。 -/
theorem f_two_pow_mul_five (a : ℕ) :
    f (2 ^ a * 5) = (∑ i ∈ Finset.range (a + 1), 2 ^ i) * (1 + 5) := by
  have := NyushiMath.sum_divisors_prod_pow (s := Finset.univ) (p := ![2, 5])
    (by simp [Fin.forall_fin_two, Nat.prime_two, Nat.prime_five]) (by decide) ![a, 1]
  simpa [f, Finset.sum_range_succ _ 1] using this

/-- 2ᵃ・3・7 の正の約数の総和は (1 + 2 + ⋯ + 2ᵃ)(1 + 3)(1 + 7)。 -/
theorem f_two_pow_mul_three_mul_seven (a : ℕ) :
    f (2 ^ a * 3 * 7) = (∑ i ∈ Finset.range (a + 1), 2 ^ i) * (1 + 3) * (1 + 7) := by
  have := NyushiMath.sum_divisors_prod_pow (s := Finset.univ) (p := ![2, 3, 7])
    (by intro i _; fin_cases i <;> norm_num) (by decide) ![a, 1, 1]
  simpa [f, Fin.prod_univ_three, Finset.sum_range_succ _ 1] using this

/-- 等比数列の和：1 + 2 + ⋯ + 2ᵏ = 2ᵏ⁺¹ - 1（引き算を使わず，1 を移項した形）。 -/
theorem sum_two_pow_add_one (k : ℕ) : ∑ i ∈ Finset.range (k + 1), 2 ^ i + 1 = 2 ^ (k + 1) := by
  have := geom_sum_mul_add 1 (k + 1)
  simpa using this

/-- (1) f(10) = 18，f(20) = 42 である。 -/
theorem part1 : f 10 = 18 ∧ f 20 = 42 := by
  constructor
  · rw [show 10 = 2 ^ 1 * 5 by norm_num, f_two_pow_mul_five]
    norm_num [Finset.sum_range_succ]
  · rw [show 20 = 2 ^ 2 * 5 by norm_num, f_two_pow_mul_five]
    norm_num [Finset.sum_range_succ]

/-- (2) 自然数 k に対して f(2ᵏ) = 2ᵏ⁺¹ - 1 である。 -/
theorem part2 (k : ℕ) (_hk : 0 < k) : (f (2 ^ k) : ℤ) = 2 ^ (k + 1) - 1 := by
  have h : f (2 ^ k) + 1 = 2 ^ (k + 1) := by
    rw [f, Nat.sum_divisors_prime_pow Nat.prime_two, sum_two_pow_add_one]
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

/-- 2ᵏ が (1 + 2 + ⋯ + 2ᵏ)m の約数ならば，1 + 2 + ⋯ + 2ᵏ = 2ᵏ⁺¹ - 1 は奇数だから，
2ᵏ は m の約数である。 -/
theorem two_pow_dvd_of_dvd_sum_mul {k m : ℕ}
    (h : 2 ^ k ∣ (∑ i ∈ Finset.range (k + 1), 2 ^ i) * m) : 2 ^ k ∣ m := by
  refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left k ?_) h
  rw [Nat.coprime_two_left, ← Nat.not_even_iff_odd]
  have := sum_two_pow_add_one k
  rw [pow_succ] at this
  grind

/-- f(2ᵏ・5) が 2ᵏ・5 の倍数ならば，6 が 2ᵏ の倍数となり，4 は 6 の約数でないから k ≦ 1。 -/
theorem le_one_of_dvd {k : ℕ} (h : 2 ^ k * 5 ∣ f (2 ^ k * 5)) : k ≤ 1 := by
  rw [f_two_pow_mul_five] at h
  have h6 : 2 ^ k ∣ 6 := two_pow_dvd_of_dvd_sum_mul (dvd_of_mul_right_dvd h)
  by_contra! hk
  exact absurd ((pow_dvd_pow 2 hk).trans h6) (by norm_num)

/-- f(2ᵏ・3・7) が 2ᵏ・3・7 の倍数ならば，4・8 = 2⁵ が 2ᵏ の倍数となるから k ≦ 5。 -/
theorem le_five_of_dvd {k : ℕ} (h : 2 ^ k * 3 * 7 ∣ f (2 ^ k * 3 * 7)) : k ≤ 5 := by
  rw [f_two_pow_mul_three_mul_seven, mul_assoc, mul_assoc] at h
  have h32 : 2 ^ k ∣ 2 ^ 5 := two_pow_dvd_of_dvd_sum_mul (dvd_of_mul_right_dvd h)
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h32

/-- (3) N = 2ᵏ・5 とするとき，f(N) が N の倍数となるような自然数 k は存在しない。 -/
theorem part3 : ¬ ∃ k N : ℕ, 0 < k ∧ N = 2 ^ k * 5 ∧ N ∣ f N := by
  rintro ⟨k, N, hk, rfl, h⟩
  obtain rfl : k = 1 := le_antisymm (le_one_of_dvd h) hk
  rw [f_two_pow_mul_five] at h
  norm_num [Finset.sum_range_succ] at h

/-- (4) N = 2ᵏ・21 とするとき，f(N) が N の倍数となるような自然数 k は存在し，そのような k と N の組は
(k, N) = (5, 672) だけである。 -/
theorem part4 :
    {(k, N) : ℕ × ℕ | 0 < k ∧ N = 2 ^ k * 21 ∧ N ∣ f N} = {(5, 672)} := by
  ext ⟨k, N⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, rfl, h⟩
    rw [show 2 ^ k * 21 = 2 ^ k * 3 * 7 by ring] at h
    have hk5 := le_five_of_dvd h
    rw [f_two_pow_mul_three_mul_seven] at h
    obtain rfl : k = 5 := by
      interval_cases k <;> first | rfl | norm_num [Finset.sum_range_succ] at h
    norm_num
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [show 672 = 2 ^ 5 * 3 * 7 by norm_num, f_two_pow_mul_three_mul_seven]
    norm_num [Finset.sum_range_succ]

namespace Alt.Bound

/-- f(2ᵏ・5) = A・2ᵏ・5 とすると，12・2ᵏ - 6 = 5A・2ᵏ から A < 12/5，つまり A ≦ 2 となる。
A = 0，1 は不適で，A = 2 のとき 2ᵏ = 3。 -/
theorem two_pow_eq_three_of_dvd {k : ℕ} (h : 2 ^ k * 5 ∣ f (2 ^ k * 5)) : 2 ^ k = 3 := by
  obtain ⟨A, hA⟩ := h
  have hs := sum_two_pow_add_one k
  rw [pow_succ] at hs
  rw [f_two_pow_mul_five] at hA
  have hA2 : A ≤ 2 := by
    by_contra! hA3
    have := Nat.mul_le_mul_left (2 ^ k * 5) hA3
    omega
  interval_cases A <;> omega

/-- f(2ᵏ・3・7) = B・2ᵏ・3・7 とすると，64・2ᵏ - 32 = 21B・2ᵏ から B < 64/21，つまり B ≦ 3 となる。
B = 0，1，2 は不適で，B = 3 のとき 2ᵏ = 2⁵。 -/
theorem two_pow_eq_of_dvd {k : ℕ} (h : 2 ^ k * 3 * 7 ∣ f (2 ^ k * 3 * 7)) : 2 ^ k = 2 ^ 5 := by
  obtain ⟨B, hB⟩ := h
  have hs := sum_two_pow_add_one k
  rw [pow_succ] at hs
  rw [f_two_pow_mul_three_mul_seven] at hB
  have hB3 : B ≤ 3 := by
    by_contra! hB4
    have := Nat.mul_le_mul_left (2 ^ k * 3 * 7) hB4
    omega
  interval_cases B <;> omega

/-- (3) 別解（商の評価）：N = 2ᵏ・5 とするとき，f(N) が N の倍数となるような自然数 k は存在しない。 -/
theorem part3 : ¬ ∃ k N : ℕ, 0 < k ∧ N = 2 ^ k * 5 ∧ N ∣ f N := by
  rintro ⟨k, N, hk, rfl, h⟩
  have h2 : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
  rw [two_pow_eq_three_of_dvd h] at h2
  norm_num at h2

/-- (4) 別解（商の評価）：N = 2ᵏ・21 とするとき，f(N) が N の倍数となるような自然数 k は存在し，
そのような k と N の組は (k, N) = (5, 672) だけである。 -/
theorem part4 :
    {(k, N) : ℕ × ℕ | 0 < k ∧ N = 2 ^ k * 21 ∧ N ∣ f N} = {(5, 672)} := by
  ext ⟨k, N⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, rfl, h⟩
    rw [show 2 ^ k * 21 = 2 ^ k * 3 * 7 by ring] at h
    obtain rfl : k = 5 := Nat.pow_right_injective le_rfl (two_pow_eq_of_dvd h)
    norm_num
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [show 672 = 2 ^ 5 * 3 * 7 by norm_num, f_two_pow_mul_three_mul_seven]
    norm_num [Finset.sum_range_succ]

end Alt.Bound

end NyushiMath.WakayamaMed.Y2025.Medicine.Problem01
