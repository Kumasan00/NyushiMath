module

public import Mathlib

/-!
# 東京大学 2026年度入試 理科 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Science/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Science.Problem06

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

/-- n の正の約数のうち 3 で割って 1 余るものの個数 f(n)。 -/
def f (n : ℕ) : ℕ := (n.divisors.filter (· % 3 = 1)).card

/-- n の正の約数のうち 3 で割って 2 余るものの個数 g(n)。 -/
def g (n : ℕ) : ℕ := (n.divisors.filter (· % 3 = 2)).card

/-! ### 重み付き約数和 -/

/-- 3 を法とする非自明な指標：3 で割って 1 余れば 1，2 余れば -1，3 の倍数なら 0。 -/
def chi : ArithmeticFunction ℤ :=
  ⟨fun d ↦ if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0, by simp⟩

/-- 3 の倍数でなければ 1，3 の倍数なら 0。 -/
def psi : ArithmeticFunction ℤ :=
  ⟨fun d ↦ if d % 3 = 0 then 0 else 1, by simp⟩

/-- χ(d) の値。 -/
theorem chi_apply (d : ℕ) : chi d = if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0 := rfl

/-- ψ(d) の値。 -/
theorem psi_apply (d : ℕ) : psi d = if d % 3 = 0 then 0 else 1 := rfl

/-- 余りは 0, 1, 2 のいずれか。 -/
theorem mod_three_cases (a : ℕ) : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega

/-- χ は完全乗法的。 -/
theorem chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  simp only [chi_apply]
  rw [Nat.mul_mod]
  rcases mod_three_cases a with ha | ha | ha <;> rcases mod_three_cases b with hb | hb | hb <;>
    simp [ha, hb]

/-- ψ は完全乗法的。 -/
theorem psi_mul (a b : ℕ) : psi (a * b) = psi a * psi b := by
  simp only [psi_apply]
  rw [Nat.mul_mod]
  rcases mod_three_cases a with ha | ha | ha <;> rcases mod_three_cases b with hb | hb | hb <;>
    simp [ha, hb]

/-- χ(aⁱ) = χ(a)ⁱ。 -/
theorem chi_pow (a i : ℕ) : chi (a ^ i) = chi a ^ i := by
  induction i with
  | zero => simp [chi_apply]
  | succ i ih => rw [pow_succ, chi_mul, ih, pow_succ]

/-- ψ(aⁱ) = ψ(a)ⁱ。 -/
theorem psi_pow (a i : ℕ) : psi (a ^ i) = psi a ^ i := by
  induction i with
  | zero => simp [psi_apply]
  | succ i ih => rw [pow_succ, psi_mul, ih, pow_succ]

/-- H(n) = Σ_{d ∣ n} χ(d)。 -/
def H : ArithmeticFunction ℤ := chi * (ζ : ArithmeticFunction ℤ)

/-- T(n) = Σ_{d ∣ n} ψ(d)。 -/
def T : ArithmeticFunction ℤ := psi * (ζ : ArithmeticFunction ℤ)

/-- H(n) = f(n) - g(n)。 -/
theorem H_eq (n : ℕ) : H n = f n - g n := by
  rw [H, coe_mul_zeta_apply, f, g, natCast_card_filter, natCast_card_filter,
    ← sum_sub_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [chi_apply]
  split_ifs <;> omega

/-- T(n) = f(n) + g(n)。 -/
theorem T_eq (n : ℕ) : T n = f n + g n := by
  rw [T, coe_mul_zeta_apply, f, g, natCast_card_filter, natCast_card_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun d _ ↦ ?_
  simp only [psi_apply]
  split_ifs <;> omega

/-- H は乗法的（χ と ζ のディリクレ積）。 -/
theorem isMultiplicative_H : H.IsMultiplicative :=
  IsMultiplicative.mul ⟨rfl, fun _ ↦ chi_mul _ _⟩ isMultiplicative_zeta.natCast

/-- T は乗法的（ψ と ζ のディリクレ積）。 -/
theorem isMultiplicative_T : T.IsMultiplicative :=
  IsMultiplicative.mul ⟨rfl, fun _ ↦ psi_mul _ _⟩ isMultiplicative_zeta.natCast

/-- 素数冪での H の値：H(pᵏ) = Σ_{i ≤ k} χ(p)ⁱ。 -/
theorem H_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    H (p ^ k) = ∑ i ∈ range (k + 1), chi p ^ i := by
  rw [H, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp [chi_pow]

/-- 素数冪での T の値：T(pᵏ) = Σ_{i ≤ k} ψ(p)ⁱ。 -/
theorem T_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    T (p ^ k) = ∑ i ∈ range (k + 1), psi p ^ i := by
  rw [T, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp [psi_pow]

/-- 0 の冪の和 Σ_{i ≤ k} 0ⁱ = 1。 -/
theorem sum_zero_pow (k : ℕ) : ∑ i ∈ range (k + 1), (0 : ℤ) ^ i = 1 := by
  rw [sum_range_succ']
  simp

/-! ### (1) n = 2800 の場合

2800 = 2⁴·5²·7 で，2 ≡ 5 ≡ 2，7 ≡ 1 (mod 3)。約数 2ᵃ5ᵇ7ᶜ の 3 で割った余りは
(-1)^(a+b) で決まる。H，T は乗法的なので素数冪ごとに計算すればよい。 -/

/-- 2800 の素因数分解：2800 = 2⁴·5²·7。 -/
theorem eq_2800 : (2800 : ℕ) = 2 ^ 4 * 5 ^ 2 * 7 ^ 1 := by norm_num

/-- 2⁴·5² と 7 は互いに素。 -/
theorem coprime_2800_left : (2 ^ 4 * 5 ^ 2 : ℕ).Coprime (7 ^ 1) := by norm_num

/-- 2⁴ と 5² は互いに素。 -/
theorem coprime_2800_right : (2 ^ 4 : ℕ).Coprime (5 ^ 2) := Nat.Coprime.pow _ _ (by norm_num)

/-- H(2800) = H(2⁴)H(5²)H(7) = (1 - 1 + 1 - 1 + 1)(1 - 1 + 1)(1 + 1) = 2。 -/
theorem H_2800 : H 2800 = 2 := by
  rw [eq_2800, isMultiplicative_H.map_mul_of_coprime coprime_2800_left,
    isMultiplicative_H.map_mul_of_coprime coprime_2800_right, H_prime_pow Nat.prime_two,
    H_prime_pow (by norm_num), H_prime_pow (by norm_num)]
  norm_num [chi_apply, sum_range_succ]

/-- T(2800) = T(2⁴)T(5²)T(7) = 5·3·2 = 30：2800 の約数 30 個はどれも 3 の倍数でない。 -/
theorem T_2800 : T 2800 = 30 := by
  rw [eq_2800, isMultiplicative_T.map_mul_of_coprime coprime_2800_left,
    isMultiplicative_T.map_mul_of_coprime coprime_2800_right, T_prime_pow Nat.prime_two,
    T_prime_pow (by norm_num), T_prime_pow (by norm_num)]
  norm_num [psi_apply, sum_range_succ]

/-- (1) f(2800) = 16, g(2800) = 14。 -/
theorem part1 : f 2800 = 16 ∧ g 2800 = 14 := by
  have hH := H_2800
  have hT := T_2800
  rw [H_eq] at hH
  rw [T_eq] at hT
  omega

/-! ### H と T の関係

`H(n) ≥ 0` であり，`H(n) ≠ 0` ならば `T(n) = H(n) u`（u は奇数）と書ける。
素数冪 pᵏ（p ≠ 3）では T = k + 1，H は p ≡ 1 なら k + 1，p ≡ 2 なら k の偶奇に応じて 1 または 0。 -/

/-- 解答の鍵となる性質：H(n) ≥ 0 かつ，H(n) = 0 または T(n)/H(n) は奇数。 -/
def Good (n : ℕ) : Prop := 0 ≤ H n ∧ (H n = 0 ∨ ∃ u : ℤ, Odd u ∧ T n = H n * u)

/-- 素数冪は `Good`。 -/
theorem good_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : Good (p ^ k) := by
  rw [Good, H_prime_pow hp, T_prime_pow hp]
  rcases mod_three_cases p with h | h | h
  · -- p = 3：H = T = 1
    have hc : chi p = 0 := by simp [chi_apply, h]
    have hs : psi p = 0 := by simp [psi_apply, h]
    rw [hc, hs, sum_zero_pow]
    exact ⟨zero_le_one, Or.inr ⟨1, odd_one, by ring⟩⟩
  · -- p ≡ 1：H = T = k + 1
    have hc : chi p = 1 := by simp [chi_apply, h]
    have hs : psi p = 1 := by simp [psi_apply, h]
    rw [hc, hs]
    exact ⟨sum_nonneg fun _ _ ↦ by positivity, Or.inr ⟨1, odd_one, by ring⟩⟩
  · -- p ≡ 2：T = k + 1，H は k が奇数なら 0，偶数なら 1
    have hc : chi p = -1 := by simp [chi_apply, h]
    have hs : psi p = 1 := by simp [psi_apply, h]
    rw [hc, hs, neg_one_geom_sum]
    split_ifs with he
    · exact ⟨le_rfl, Or.inl rfl⟩
    · refine ⟨zero_le_one, Or.inr ⟨((k + 1 : ℕ) : ℤ), (Nat.not_even_iff_odd.mp he).natCast, ?_⟩⟩
      simp

/-- 互いに素な積について `Good` は閉じている。 -/
theorem good_mul {a b : ℕ} (hab : a.Coprime b) (ha : Good a) (hb : Good b) : Good (a * b) := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  rw [Good, isMultiplicative_H.map_mul_of_coprime hab, isMultiplicative_T.map_mul_of_coprime hab]
  refine ⟨mul_nonneg ha₀ hb₀, ?_⟩
  rcases ha₁ with h | ⟨u, hu, hTa⟩
  · simp [h]
  rcases hb₁ with h | ⟨v, hv, hTb⟩
  · simp [h]
  exact Or.inr ⟨u * v, hu.mul hv, by rw [hTa, hTb]; ring⟩

/-- すべての n は `Good`。 -/
theorem good (n : ℕ) : Good n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ => exact good_prime_pow hp k
  | zero => simp [Good]
  | one => simpa using good_prime_pow Nat.prime_two 0
  | coprime a b _ _ hab ha hb => exact good_mul hab ha hb

/-- (2) f(n) ≥ g(n)。 -/
theorem part2 (n : ℕ) (_hn : 0 < n) : g n ≤ f n := by
  have h := (good n).1
  rw [H_eq] at h
  omega

/-- n = 7ᵃ·2ᵇ での H, T の値。7 ≡ 1, 2 ≡ 2 (mod 3)。 -/
theorem H_T_seven_two (a b : ℕ) :
    H (7 ^ a * 2 ^ b) = (a + 1) * (if Even (b + 1) then 0 else 1) ∧
      T (7 ^ a * 2 ^ b) = (a + 1) * (b + 1) := by
  have hc : (7 ^ a).Coprime (2 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
  rw [isMultiplicative_H.map_mul_of_coprime hc, isMultiplicative_T.map_mul_of_coprime hc,
    H_prime_pow (by norm_num), H_prime_pow Nat.prime_two, T_prime_pow (by norm_num),
    T_prime_pow Nat.prime_two]
  norm_num [chi_apply, psi_apply, neg_one_geom_sum]

/-- n = 7ᵃ·2ᵇ で g(n) = 15 かつ f(n) = v となる例。 -/
theorem exists_of_seven_two (a b v : ℕ)
    (h : ((a + 1) * (b + 1) - (a + 1) * (if Even (b + 1) then 0 else 1) : ℤ) = 30)
    (hv : ((a + 1) * (b + 1) + (a + 1) * (if Even (b + 1) then 0 else 1) : ℤ) = 2 * v) :
    ∃ n, 0 < n ∧ g n = 15 ∧ f n = v := by
  obtain ⟨hH, hT⟩ := H_T_seven_two a b
  rw [H_eq] at hH
  rw [T_eq] at hT
  refine ⟨7 ^ a * 2 ^ b, by positivity, ?_, ?_⟩ <;> omega

/-- (3) g(n) = 15 のとき f(n) のとりうる値は 15, 16, 18, 20, 30。 -/
theorem part3 (v : ℕ) :
    (∃ n, 0 < n ∧ g n = 15 ∧ f n = v) ↔ v ∈ ({15, 16, 18, 20, 30} : Set ℕ) := by
  constructor
  · rintro ⟨n, -, hg, rfl⟩
    obtain ⟨h0, hH⟩ := good n
    rw [H_eq, hg] at h0
    rw [H_eq, T_eq, hg] at hH
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hH with h | ⟨u, ⟨w, rfl⟩, hT⟩
    · omega
    -- f - 15 = h とおくと f + 15 = h u，u = 2w + 1 より h w = 15。
    obtain ⟨h, hh⟩ : ∃ h : ℤ, h = f n - 15 := ⟨_, rfl⟩
    have hw : h * w = 15 := by
      have : 2 * (h * w) = 2 * 15 := by rw [hh]; push_cast at hT; linear_combination -hT
      omega
    have hdvd : h ∣ 15 := ⟨w, hw.symm⟩
    have hle : h ≤ 15 := Int.le_of_dvd (by norm_num) hdvd
    have hpos : 0 ≤ h := by push_cast at h0; omega
    interval_cases h <;> norm_num at hdvd <;> omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact exists_of_seven_two 0 29 _ (by norm_num [Nat.even_iff]) (by norm_num [Nat.even_iff])
    · exact exists_of_seven_two 0 30 _ (by norm_num [Nat.even_iff]) (by norm_num [Nat.even_iff])
    · exact exists_of_seven_two 2 10 _ (by norm_num [Nat.even_iff]) (by norm_num [Nat.even_iff])
    · exact exists_of_seven_two 4 6 _ (by norm_num [Nat.even_iff]) (by norm_num [Nat.even_iff])
    · exact exists_of_seven_two 14 2 _ (by norm_num [Nat.even_iff]) (by norm_num [Nat.even_iff])

end NyushiMath.Tokyo.Y2026.Science.Problem06
