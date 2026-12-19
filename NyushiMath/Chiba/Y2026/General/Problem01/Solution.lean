module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem01

open Finset Nat

/-! ### (1) -/

/-- 素因数分解 15120 = 2⁴ · 3³ · 5 · 7。 -/
theorem factorization_15120 : 15120 = 2 ^ 4 * 3 ^ 3 * 5 * 7 := by norm_num

/-- 15120 = 2⁴ · 3³ · 5 · 7 の正の約数の個数は (4 + 1)(3 + 1)(1 + 1)(1 + 1)。 -/
theorem card_divisors_15120 :
    #(Nat.divisors 15120) = (4 + 1) * (3 + 1) * (1 + 1) * (1 + 1) := by
  rw [factorization_15120, Nat.Coprime.card_divisors_mul (by norm_num),
    Nat.Coprime.card_divisors_mul (by norm_num), Nat.Coprime.card_divisors_mul (by norm_num),
    Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_three,
    Nat.prime_five.divisors, (by norm_num : Nat.Prime 7).divisors, card_map, card_map, card_range,
    card_range, card_pair (by norm_num), card_pair (by norm_num)]

/-- 15120 = 2⁴ · 3³ · 5 · 7 の正の約数の総和は
(1 + 2 + 2² + 2³ + 2⁴)(1 + 3 + 3² + 3³)(1 + 5)(1 + 7)。 -/
theorem sum_divisors_15120 :
    ∑ d ∈ Nat.divisors 15120, d =
      (1 + 2 + 2 ^ 2 + 2 ^ 3 + 2 ^ 4) * (1 + 3 + 3 ^ 2 + 3 ^ 3) * (1 + 5) * (1 + 7) := by
  rw [factorization_15120, Nat.Coprime.sum_divisors_mul (by norm_num),
    Nat.Coprime.sum_divisors_mul (by norm_num), Nat.Coprime.sum_divisors_mul (by norm_num),
    Nat.sum_divisors_prime_pow Nat.prime_two, Nat.sum_divisors_prime_pow Nat.prime_three,
    Nat.prime_five.divisors, (by norm_num : Nat.Prime 7).divisors, sum_pair (by norm_num),
    sum_pair (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one]

/-- (1) 15120 の正の約数の個数は 80，正の約数の総和は 59520。 -/
theorem part1 : #(Nat.divisors 15120) = 80 ∧ ∑ d ∈ Nat.divisors 15120, d = 59520 := by
  rw [card_divisors_15120, sum_divisors_15120]
  norm_num

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 事象 E の確率：さいころを n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-! ### (2) -/

/-- 2 回の目の和 k + m は 2 以上 12 以下。 -/
theorem add_mem_Icc (p : Fin 6 × Fin 6) : face p.1 + face p.2 ∈ Icc 2 12 := by
  have h₁ := p.1.isLt
  have h₂ := p.2.isLt
  rw [mem_Icc]
  unfold face
  omega

/-- k + m = s（2 ≤ s ≤ 12）となる (k, m) の組は，k を決めると m = s - k が決まるので，
k の範囲 max(1, s - 6) ≤ k ≤ min(6, s - 1) の個数，すなわち 6 - |s - 7| 通り。 -/
theorem card_add_eq {s : ℕ} (hs : s ∈ Icc 2 12) :
    (#{p : Fin 6 × Fin 6 | face p.1 + face p.2 = s} : ℤ) = 6 - |(s : ℤ) - 7| := by
  rw [mem_Icc] at hs
  have himage : ({p : Fin 6 × Fin 6 | face p.1 + face p.2 = s} : Finset _).image
      (fun p ↦ (face p.1 : ℤ)) = Icc (max 1 ((s : ℤ) - 6)) (min 6 ((s : ℤ) - 1)) := by
    ext k
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Icc, le_min_iff, max_le_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h₁ := p.1.isLt
      have h₂ := p.2.isLt
      unfold face at hp ⊢
      omega
    · rintro ⟨⟨hk₁, hk₂⟩, hk₃, hk₄⟩
      refine ⟨(⟨k.toNat - 1, by omega⟩, ⟨s - k.toNat - 1, by omega⟩), ?_, ?_⟩
      · unfold face
        simp only
        omega
      · unfold face
        simp only
        omega
  rw [← Finset.card_image_of_injOn (f := fun p : Fin 6 × Fin 6 ↦ (face p.1 : ℤ)), himage,
    Int.card_Icc]
  · rcases le_total (s : ℤ) 7 with h | h
    · rw [abs_of_nonpos (by omega), max_eq_left (by omega), min_eq_right (by omega)]
      omega
    · rw [abs_of_nonneg (by omega), max_eq_right (by omega), min_eq_left (by omega)]
      omega
  · intro p hp q hq hpq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    simp only [Nat.cast_inj] at hpq
    unfold face at hp hq hpq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- k + m が n で割り切れる (k, m) の組の数は，2 以上 12 以下の n の倍数 s それぞれについての，
k + m = s となる組の数 6 - |s - 7| の和。 -/
theorem card_dvd_add_eq_sum (n : ℕ) :
    (#{p : Fin 6 × Fin 6 | n ∣ face p.1 + face p.2} : ℤ) =
      ∑ s ∈ Icc 2 12 with n ∣ s, (6 - |(s : ℤ) - 7|) := by
  rw [card_eq_sum_card_fiberwise (f := fun p ↦ face p.1 + face p.2) (t := {s ∈ Icc 2 12 | n ∣ s}),
    Nat.cast_sum]
  · refine sum_congr rfl fun s hs ↦ ?_
    rw [filter_filter, ← card_add_eq (mem_filter.1 hs).1]
    refine congrArg (fun A : Finset (Fin 6 × Fin 6) ↦ ((#A : ℕ) : ℤ))
      (filter_congr fun p _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩)
    rw [h]
    exact (mem_filter.1 hs).2
  · intro p hp
    exact mem_coe.2 (mem_filter.2 ⟨add_mem_Icc p, (mem_filter.1 (mem_coe.1 hp)).2⟩)

/-- 3 回目の目 n ごとに，k + m が n で割り切れる (k, m) の組は，n = 1, 2, …, 6 の順に
36, 18, 12, 9, 7, 6 通り（2 以上 12 以下の n の倍数 s について 6 - |s - 7| を足す）。 -/
theorem card_dvd_add (n : Fin 6) :
    #{p : Fin 6 × Fin 6 | face n ∣ face p.1 + face p.2} = ![36, 18, 12, 9, 7, 6] n := by
  rw [← Nat.cast_inj (R := ℤ), card_dvd_add_eq_sum]
  fin_cases n <;> decide

/-- 3 回目の目が n である目の出方のうち，k + m が n で割り切れるものは，k + m が n で割り切れる
(k, m) の組と 1 対 1 に対応する。 -/
theorem card_filter_eq (n : Fin 6) :
    #{ω ∈ ({ω | face (ω 2) ∣ face (ω 0) + face (ω 1)} : Finset (Fin 3 → Fin 6)) | ω 2 = n} =
      #{p : Fin 6 × Fin 6 | face n ∣ face p.1 + face p.2} := by
  refine card_nbij' (fun ω ↦ (ω 0, ω 1)) (fun p ↦ ![p.1, p.2, n]) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hω ⊢
    rw [← hω.2]
    exact hω.1
  · intro p hp
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp, rfl⟩
  · intro ω hω
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hω
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact congrArg Fin.val hω.2.symm
  · intro p _
    rfl

/-- k + m が n で割り切れる (k, m, n) の組は 36 + 18 + 12 + 9 + 7 + 6 = 88 通り。 -/
theorem card_dvd : #{ω : Fin 3 → Fin 6 | face (ω 2) ∣ face (ω 0) + face (ω 1)} = 88 := by
  rw [card_eq_sum_card_fiberwise (f := fun ω ↦ ω 2) (t := univ) (fun ω _ ↦ mem_coe.2 (mem_univ _)),
    sum_congr rfl fun n _ ↦ (card_filter_eq n).trans (card_dvd_add n)]
  rfl

/-- (2) さいころを 3 回投げて出た目を順に k，m，n とするとき，k + m が n で割り切れる確率は
11/27。 -/
theorem part2 : prob 3 (fun ω ↦ face (ω 2) ∣ face (ω 0) + face (ω 1)) = 11 / 27 := by
  rw [prob, card_dvd]
  norm_num

namespace Alt.Residue

/-- k + m が n で割り切れるのは，m を n で割った余りが，n から k の余りを引いたものを n で割った
余りに等しいとき。 -/
theorem dvd_add_iff_mod_eq {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    n ∣ a + b ↔ b % n = (n - a % n) % n := by
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (Nat.mod_lt _ hn).le, ZMod.natCast_self, ZMod.natCast_mod, Nat.cast_add, zero_sub,
    add_eq_zero_iff_eq_neg']

/-- (k, m) の組の数は，1 回目の目 k ごとの，k + m が n で割り切れる 2 回目の目 m の個数の和。 -/
theorem card_dvd_add_eq_sum (n : ℕ) :
    #{p : Fin 6 × Fin 6 | n ∣ face p.1 + face p.2} =
      ∑ k : Fin 6, #{m : Fin 6 | n ∣ face k + face m} := by
  simp only [card_filter]
  exact Fintype.sum_prod_type _

/-- 1 回目の目 k を決めると，k + m が n で割り切れる 2 回目の目 m は，n で割った余りが
(n - (k の余り)) を n で割った余りであるもの。 -/
theorem card_dvd_add_left {n : ℕ} (hn : 0 < n) (k : Fin 6) :
    #{m : Fin 6 | n ∣ face k + face m} = #{m : Fin 6 | face m % n = (n - face k % n) % n} := by
  simp only [dvd_add_iff_mod_eq hn]

/-- n が 6 の約数なら，1 から 6 までの整数は n で割った余りがどれも同じ個数ずつあり，
余りが r（r < n）のものは 6/n 個。 -/
theorem card_mod_eq_of_dvd_six {n : ℕ} (hn : n ∣ 6) {r : ℕ} (hr : r < n) :
    #{d : Fin 6 | face d % n = r} = 6 / n := by
  have : n ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨hn, by norm_num⟩
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl <;> interval_cases r <;> decide

/-- n が 6 の約数なら，k ごとに k + m が n で割り切れる m は 6/n 個あるので，
(k, m) の組は 6 · 6/n 通り。 -/
theorem card_dvd_add_of_dvd_six {n : ℕ} (hn : n ∣ 6) :
    #{p : Fin 6 × Fin 6 | n ∣ face p.1 + face p.2} = 6 * (6 / n) := by
  have hn₀ : 0 < n := Nat.pos_of_dvd_of_pos hn (by norm_num)
  rw [card_dvd_add_eq_sum]
  simp only [card_dvd_add_left hn₀, card_mod_eq_of_dvd_six hn (Nat.mod_lt _ hn₀), sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- 1 回目の目 k を n で割った余り r でまとめると，(k, m) の組の数は，r ごとの
（余りが r の目の個数）×（余りが (n - r) を n で割った余りである目の個数）の和。 -/
theorem card_dvd_add_eq_sum_mul {n : ℕ} (hn : 0 < n) :
    #{p : Fin 6 × Fin 6 | n ∣ face p.1 + face p.2} =
      ∑ r ∈ range n, #{d : Fin 6 | face d % n = r} * #{d : Fin 6 | face d % n = (n - r) % n} := by
  rw [card_dvd_add_eq_sum]
  simp only [card_dvd_add_left hn]
  rw [← sum_fiberwise_of_maps_to (t := range n) (g := fun k : Fin 6 ↦ face k % n)
    fun k _ ↦ mem_range.2 (Nat.mod_lt _ hn)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_congr rfl fun k hk ↦ by rw [(mem_filter.1 hk).2], sum_const, smul_eq_mul]

/-- 1, 2, …, 6 を 4 で割った余りは 1, 2, 3, 0, 1, 2 で，余りが 0, 1, 2, 3 のものはそれぞれ
1, 2, 2, 1 個。 -/
theorem card_mod_four :
    #{d : Fin 6 | face d % 4 = 0} = 1 ∧ #{d : Fin 6 | face d % 4 = 1} = 2 ∧
      #{d : Fin 6 | face d % 4 = 2} = 2 ∧ #{d : Fin 6 | face d % 4 = 3} = 1 := by
  decide

/-- 1, 2, …, 6 を 5 で割った余りは 1, 2, 3, 4, 0, 1 で，余りが 0, 1, 2, 3, 4 のものはそれぞれ
1, 2, 1, 1, 1 個。 -/
theorem card_mod_five :
    #{d : Fin 6 | face d % 5 = 0} = 1 ∧ #{d : Fin 6 | face d % 5 = 1} = 2 ∧
      #{d : Fin 6 | face d % 5 = 2} = 1 ∧ #{d : Fin 6 | face d % 5 = 3} = 1 ∧
        #{d : Fin 6 | face d % 5 = 4} = 1 := by
  decide

/-- n = 4 のとき，余りの和が 4 の倍数になる余りの組 (0, 0), (1, 3), (2, 2), (3, 1) について
足して，(k, m) の組は 1 · 1 + 2 · 1 + 2 · 2 + 1 · 2 = 9 通り。 -/
theorem card_dvd_add_four : #{p : Fin 6 × Fin 6 | 4 ∣ face p.1 + face p.2} = 9 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := card_mod_four
  rw [card_dvd_add_eq_sum_mul (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num only [h₀, h₁, h₂, h₃]

/-- n = 5 のとき，余りの和が 5 の倍数になる余りの組 (0, 0), (1, 4), (2, 3), (3, 2), (4, 1) について
足して，(k, m) の組は 1 · 1 + 2 · 1 + 1 · 1 + 1 · 1 + 1 · 2 = 7 通り。 -/
theorem card_dvd_add_five : #{p : Fin 6 × Fin 6 | 5 ∣ face p.1 + face p.2} = 7 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := card_mod_five
  rw [card_dvd_add_eq_sum_mul (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  norm_num only [h₀, h₁, h₂, h₃, h₄]

/-- 3 回目の目 n ごとに，k + m が n で割り切れる (k, m) の組は，n = 1, 2, 3, 6 では 36/n 通り，
n = 4, 5 では余りの組で数えて 9, 7 通り。 -/
theorem card_dvd_add (n : Fin 6) :
    #{p : Fin 6 × Fin 6 | face n ∣ face p.1 + face p.2} = ![36, 18, 12, 9, 7, 6] n := by
  fin_cases n
  · exact card_dvd_add_of_dvd_six (n := 1) (by norm_num)
  · exact card_dvd_add_of_dvd_six (n := 2) (by norm_num)
  · exact card_dvd_add_of_dvd_six (n := 3) (by norm_num)
  · exact card_dvd_add_four
  · exact card_dvd_add_five
  · exact card_dvd_add_of_dvd_six (n := 6) (by norm_num)

/-- k + m が n で割り切れる (k, m, n) の組は 36 + 18 + 12 + 9 + 7 + 6 = 88 通り。 -/
theorem card_dvd : #{ω : Fin 3 → Fin 6 | face (ω 2) ∣ face (ω 0) + face (ω 1)} = 88 := by
  rw [card_eq_sum_card_fiberwise (f := fun ω ↦ ω 2) (t := univ) (fun ω _ ↦ mem_coe.2 (mem_univ _)),
    sum_congr rfl fun n _ ↦ (card_filter_eq n).trans (card_dvd_add n)]
  rfl

/-- (2) 別解（余りで数える）：さいころを 3 回投げて出た目を順に k，m，n とするとき，
k + m が n で割り切れる確率は 11/27。 -/
theorem part2 : prob 3 (fun ω ↦ face (ω 2) ∣ face (ω 0) + face (ω 1)) = 11 / 27 := by
  rw [prob, card_dvd]
  norm_num

end Alt.Residue

/-! ### (3) -/

/-- 6! = 720。 -/
theorem factorial_six : (6 ! : ℝ) = 720 := by
  norm_num [Nat.factorial]

/-- 6! = 720 < 729 = 3⁶ より ⁶√(6!) < 3。 -/
theorem rpow_factorial_lt : (6 ! : ℝ) ^ ((1 : ℝ) / 6) < 3 := by
  calc (6 ! : ℝ) ^ ((1 : ℝ) / 6) < ((3 : ℝ) ^ 6) ^ ((1 : ℝ) / 6) :=
        Real.rpow_lt_rpow (by positivity) (by rw [factorial_six]; norm_num) (by norm_num)
    _ = 3 := by
        rw [one_div]
        exact_mod_cast Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : 6 ≠ 0)

/-- 6³ = 216 < 720 = 6! で，底 6 は 1 より大きいから 3 < log₆(6!)。 -/
theorem lt_logb_factorial : 3 < Real.logb 6 (6 !) := by
  calc (3 : ℝ) = Real.logb 6 (6 ^ (3 : ℝ)) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ < Real.logb 6 (6 !) :=
        Real.logb_lt_logb (by norm_num) (by positivity) (by rw [factorial_six]; norm_num)

/-- (3) ⁶√(6!) < 3 < log₆(6!) で，log₆(6!) のほうが大きく，3 はその間にある整数。 -/
theorem part3 : (6 ! : ℝ) ^ ((1 : ℝ) / 6) < 3 ∧ 3 < Real.logb 6 (6 !) := by
  exact ⟨rpow_factorial_lt, lt_logb_factorial⟩

end NyushiMath.Chiba.Y2026.General.Problem01
