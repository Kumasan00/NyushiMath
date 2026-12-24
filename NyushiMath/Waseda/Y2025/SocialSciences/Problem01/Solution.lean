module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 社会科学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SocialSciences/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SocialSciences.Problem01

/-- fₚ(n)：nᵖ の 1 の位の数（10 で割った余り）。 -/
def f (p n : ℕ) : ℕ := n ^ p % 10

/-- nᵖ の 1 の位の数は，n の 1 の位の数だけで決まる。 -/
theorem f_mod_ten (p n : ℕ) : f p (n % 10) = f p n := (Nat.pow_mod n p 10).symm

/-- n² の 1 の位の数は 0，1，4，5，6，9 のいずれか（n の 1 の位の数 0，1，…，9 で場合分けする）。 -/
theorem f_two_mem (n : ℕ) : f 2 n ∈ ({0, 1, 4, 5, 6, 9} : Set ℕ) := by
  rw [← f_mod_ten]
  have h : n % 10 < 10 := Nat.mod_lt n (by norm_num)
  interval_cases n % 10 <;> simp [f]

/-- (1) f₂(n)（n は自然数）の取りうる値は 0，1，4，5，6，9。 -/
theorem part1 : f 2 '' Set.Ici 1 = {0, 1, 4, 5, 6, 9} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨n, -, rfl⟩
    exact f_two_mem n
  · -- 0，1，4，5，6，9 はそれぞれ n = 10，1，2，5，4，3 でとる
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨10, by simp, rfl⟩, ⟨1, by simp, rfl⟩, ⟨2, by simp, rfl⟩, ⟨5, by simp, rfl⟩,
      ⟨4, by simp, rfl⟩, ⟨3, by simp, rfl⟩]

/-- n⁵ と n の 1 の位の数は等しい（n の 1 の位の数 0，1，…，9 で場合分けする）。 -/
theorem pow_five_modEq (n : ℕ) : n ^ 5 ≡ n [MOD 10] := by
  have key : f 5 (n % 10) = n % 10 := by
    have h : n % 10 < 10 := Nat.mod_lt n (by norm_num)
    interval_cases n % 10 <;> rfl
  rwa [f_mod_ten] at key

/-- (2) 自然数 n に対して f₅(n) - f₁(n) = 0。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) : (f 5 n : ℤ) - f 1 n = 0 := by
  have h : f 5 n = f 1 n := by
    rw [f, f, pow_one]
    exact pow_five_modEq n
  rw [h, sub_self]

/-- n¹⁰⁰ と n⁴ の 1 の位の数は等しい（n⁵ ≡ n より n¹⁰⁰ = (n²⁰)⁵ ≡ n²⁰ = (n⁴)⁵ ≡ n⁴）。 -/
theorem f_hundred_eq_f_four (n : ℕ) : f 100 n = f 4 n := by
  have h₁ : n ^ 100 ≡ n ^ 20 [MOD 10] := by
    have h := pow_five_modEq (n ^ 20)
    rwa [← pow_mul] at h
  have h₂ : n ^ 20 ≡ n ^ 4 [MOD 10] := by
    have h := pow_five_modEq (n ^ 4)
    rwa [← pow_mul] at h
  exact h₁.trans h₂

/-- n⁴ の 1 の位の数は 0，1，5，6 のいずれか（n⁴ = (n²)² なので，n² の 1 の位の数
0，1，4，5，6，9 で場合分けする）。 -/
theorem f_four_mem (n : ℕ) : f 4 n ∈ ({0, 1, 5, 6} : Set ℕ) := by
  have h : f 4 n = f 2 (f 2 n) := by
    rw [f, f, f, ← Nat.pow_mod, ← pow_mul]
  rw [h]
  rcases f_two_mem n with h | h | h | h | h | h <;> rw [h] <;> simp [f]

/-- (3) f₁₀₀(n)（n は自然数）の取りうる値は 0，1，5，6。 -/
theorem part3 : f 100 '' Set.Ici 1 = {0, 1, 5, 6} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨n, -, rfl⟩
    rw [f_hundred_eq_f_four]
    exact f_four_mem n
  · -- 0，1，5，6 はそれぞれ n = 10，1，5，2 でとる
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨10, by simp, f_hundred_eq_f_four 10⟩, ⟨1, by simp, f_hundred_eq_f_four 1⟩,
      ⟨5, by simp, f_hundred_eq_f_four 5⟩, ⟨2, by simp, f_hundred_eq_f_four 2⟩]

namespace Alt.Factorization

/-- n⁵ - n = (n - 2)(n - 1)n(n + 1)(n + 2) + 5(n - 1)n(n + 1) は 10 の倍数（連続する5整数の積は
10 の倍数，連続する2整数の積は偶数）。 -/
theorem ten_dvd_pow_five_sub (n : ℤ) : 10 ∣ n ^ 5 - n := by
  have h₁ : (10 : ℤ) ∣ (n - 2) * (n - 1) * n * (n + 1) * (n + 2) := by
    have h := Nat.factorial_coe_dvd_prod 5 (n - 2)
    have h' : ∏ i ∈ Finset.range 5, (n - 2 + (i : ℤ)) =
        (n - 2) * (n - 1) * n * (n + 1) * (n + 2) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]
      push_cast
      ring
    rw [h'] at h
    exact (show (10 : ℤ) ∣ (Nat.factorial 5 : ℕ) by norm_num [Nat.factorial]).trans h
  have h₂ : (10 : ℤ) ∣ 5 * ((n - 1) * (n * (n + 1))) :=
    mul_dvd_mul_left 5 ((Int.even_mul_succ_self n).two_dvd.mul_left (n - 1))
  have h := dvd_add h₁ h₂
  ring_nf at h ⊢
  exact h

/-- (2) 別解（因数分解）：自然数 n に対して f₅(n) - f₁(n) = 0。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) : (f 5 n : ℤ) - f 1 n = 0 := by
  have h := ten_dvd_pow_five_sub n
  rw [f, f, pow_one]
  push_cast
  omega

end Alt.Factorization

namespace Alt.Fermat

/-- フェルマーの小定理：素数 p に対して nᵖ ≡ n (mod p)。 -/
theorem pow_prime_modEq (p n : ℕ) [Fact p.Prime] : n ^ p ≡ n [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ZMod.pow_card _

/-- (2) 別解（フェルマーの小定理）：自然数 n に対して f₅(n) - f₁(n) = 0。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) : (f 5 n : ℤ) - f 1 n = 0 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  -- n⁵ ≡ n (mod 5) であり，n⁵ と n の偶奇は一致する
  have h₅ : n ^ 5 % 5 = n % 5 := pow_prime_modEq 5 n
  have h₂ : n ^ 5 % 2 = n % 2 := by
    have h : n ^ 5 % 2 = 0 ↔ n % 2 = 0 := by
      simp only [← Nat.even_iff, Nat.even_pow' (show 5 ≠ 0 by norm_num)]
    omega
  rw [f, f, pow_one]
  omega

/-- n¹⁰⁰ を 5 で割った余りは，n が 5 の倍数なら 0，そうでなければ 1（n⁴ ≡ 1 (mod 5) の 25 乗）。 -/
theorem pow_hundred_mod_five (n : ℕ) :
    n % 5 = 0 ∧ n ^ 100 % 5 = 0 ∨ n % 5 ≠ 0 ∧ n ^ 100 % 5 = 1 := by
  by_cases h : n % 5 = 0
  · exact .inl ⟨h, Nat.mod_eq_zero_of_dvd
      ((Nat.dvd_of_mod_eq_zero h).trans (dvd_pow_self n (by norm_num)))⟩
  · have hc : n.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 fun h' ↦ h (Nat.mod_eq_zero_of_dvd h')).symm
    have h₄ : n ^ 4 ≡ 1 [MOD 5] := by
      simpa only [Nat.totient_prime Nat.prime_five] using Nat.ModEq.pow_totient hc
    have h₁₀₀ := h₄.pow 25
    rw [← pow_mul, one_pow] at h₁₀₀
    exact .inr ⟨h, h₁₀₀⟩

/-- n¹⁰⁰ と n の偶奇は一致する。 -/
theorem pow_hundred_mod_two (n : ℕ) : n ^ 100 % 2 = n % 2 := by
  have h : n ^ 100 % 2 = 0 ↔ n % 2 = 0 := by
    simp only [← Nat.even_iff, Nat.even_pow' (show 100 ≠ 0 by norm_num)]
  omega

/-- (3) 別解（フェルマーの小定理）：f₁₀₀(n)（n は自然数）の取りうる値は 0，1，5，6。 -/
theorem part3 : f 100 '' Set.Ici 1 = {0, 1, 5, 6} := by
  ext y
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_insert_iff, Set.mem_singleton_iff, f]
  constructor
  · -- 5 で割った余りが 0 か 1 なので，1 の位の数は 0，5，1，6 のいずれか
    rintro ⟨n, -, rfl⟩
    have := pow_hundred_mod_five n
    omega
  · -- 0，1，5，6 はそれぞれ n = 10，1，5，2 でとる（5 で割った余りと偶奇から決まる）
    have key (n : ℕ) := And.intro (pow_hundred_mod_five n) (pow_hundred_mod_two n)
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨10, by norm_num, by have := key 10; omega⟩
    · exact ⟨1, le_rfl, by have := key 1; omega⟩
    · exact ⟨5, by norm_num, by have := key 5; omega⟩
    · exact ⟨2, by norm_num, by have := key 2; omega⟩

end Alt.Fermat

end NyushiMath.Waseda.Y2025.SocialSciences.Problem01
