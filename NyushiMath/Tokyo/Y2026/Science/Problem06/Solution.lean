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

/-! ### (2)(3) n = 3^c·A·B への分解

n の素因数を，3，3 で割って 1 余るもの，2 余るものに分けて n = 3^c·A·B と表すと，
f(n) = d(A)·f(B)，g(n) = d(A)·g(B)（d(A) は A の約数の個数）。互いに素な積について
f − g は積に分かれ，3 で割って 2 余る素数 q について f(q^b) − g(q^b) は 1 または 0 なので，
f(B) − g(B) は 0 または 1。 -/

/-- 積 ab が 3 で割って 1 余るのは，a，b がともに 1 余るか，ともに 2 余るとき。 -/
theorem mul_mod_three_eq_one (a b : ℕ) :
    (if a * b % 3 = 1 then 1 else 0 : ℕ) =
      (if a % 3 = 1 then 1 else 0) * (if b % 3 = 1 then 1 else 0) +
        (if a % 3 = 2 then 1 else 0) * (if b % 3 = 2 then 1 else 0) := by
  rw [Nat.mul_mod]
  rcases mod_three_cases a with ha | ha | ha <;> rcases mod_three_cases b with hb | hb | hb <;>
    simp [ha, hb]

/-- 積 ab が 3 で割って 2 余るのは，a，b の一方が 1 余り他方が 2 余るとき。 -/
theorem mul_mod_three_eq_two (a b : ℕ) :
    (if a * b % 3 = 2 then 1 else 0 : ℕ) =
      (if a % 3 = 1 then 1 else 0) * (if b % 3 = 2 then 1 else 0) +
        (if a % 3 = 2 then 1 else 0) * (if b % 3 = 1 then 1 else 0) := by
  rw [Nat.mul_mod]
  rcases mod_three_cases a with ha | ha | ha <;> rcases mod_three_cases b with hb | hb | hb <;>
    simp [ha, hb]

/-- 互いに素な m，k の積の約数は，m の約数 a と k の約数 b の積 ab としてただ1通りに表せる。 -/
theorem sum_divisors_mul {M : Type*} [AddCommMonoid M] {m k : ℕ} (h : m.Coprime k)
    (φ : ℕ → M) :
    ∑ d ∈ (m * k).divisors, φ d = ∑ a ∈ m.divisors, ∑ b ∈ k.divisors, φ (a * b) := by
  rw [h.divisors_mul, sum_map, ← sum_product' (f := fun a b ↦ φ (a * b))]
  exact sum_attach (m.divisors ×ˢ k.divisors) (fun p ↦ φ (p.1 * p.2))

/-- 互いに素な m，k について f(mk) = f(m)f(k) + g(m)g(k)。 -/
theorem f_mul {m k : ℕ} (h : m.Coprime k) : f (m * k) = f m * f k + g m * g k := by
  simp only [f, g, card_filter]
  rw [sum_divisors_mul h, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun b _ ↦ mul_mod_three_eq_one a b

/-- 互いに素な m，k について g(mk) = f(m)g(k) + g(m)f(k)。 -/
theorem g_mul {m k : ℕ} (h : m.Coprime k) : g (m * k) = f m * g k + g m * f k := by
  simp only [f, g, card_filter]
  rw [sum_divisors_mul h, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun b _ ↦ mul_mod_three_eq_two a b

/-- 互いに素な m，k について (f − g)(mk) = (f − g)(m)·(f − g)(k)。 -/
theorem f_sub_g_mul {m k : ℕ} (h : m.Coprime k) :
    (f (m * k) : ℤ) - g (m * k) = (f m - g m) * (f k - g k) := by
  rw [f_mul h, g_mul h]
  push_cast
  ring

/-- 3 で割って 1 余る素因数だけをもつ正の整数は 3 で割って 1 余る。 -/
theorem mod_three_of_forall_one {d : ℕ} (hd : d ≠ 0)
    (h : ∀ p, p.Prime → p ∣ d → p % 3 = 1) : d % 3 = 1 := by
  induction d using induction_on_primes with
  | zero => exact absurd rfl hd
  | one => rfl
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := right_ne_zero_of_mul hd
    have hpa := ih ha fun r hr hra ↦ h r hr (dvd_mul_of_dvd_right hra p)
    rw [Nat.mul_mod, h p hp (dvd_mul_right p a), hpa]

/-- A の素因数がすべて 3 で割って 1 余るとき，A の約数はすべて 3 で割って 1 余るので，
f(A) は A の約数の個数。 -/
theorem f_of_forall_one {A : ℕ} (hA : 0 < A) (h : ∀ p, p.Prime → p ∣ A → p % 3 = 1) :
    f A = #A.divisors := by
  rw [f, filter_true_of_mem]
  intro d hd
  rw [Nat.mem_divisors] at hd
  exact mod_three_of_forall_one (Nat.pos_of_dvd_of_pos hd.1 hA).ne'
    fun p hp hpd ↦ h p hp (hpd.trans hd.1)

/-- A の素因数がすべて 3 で割って 1 余るとき，g(A) = 0。 -/
theorem g_of_forall_one {A : ℕ} (hA : 0 < A) (h : ∀ p, p.Prime → p ∣ A → p % 3 = 1) :
    g A = 0 := by
  rw [g, card_eq_zero, filter_eq_empty_iff]
  intro d hd
  rw [Nat.mem_divisors] at hd
  rw [mod_three_of_forall_one (Nat.pos_of_dvd_of_pos hd.1 hA).ne'
    fun p hp hpd ↦ h p hp (hpd.trans hd.1)]
  decide

/-- 3^c の約数 3^i のうち 3 の倍数でないのは 1（i = 0）だけなので，f(3^c) = 1。 -/
theorem f_three_pow (c : ℕ) : f (3 ^ c) = 1 := by
  rw [f, card_filter, Nat.divisors_prime_pow Nat.prime_three, sum_map, sum_range_succ']
  simp [pow_succ, Nat.mul_mod_left]

/-- g(3^c) = 0。 -/
theorem g_three_pow (c : ℕ) : g (3 ^ c) = 0 := by
  rw [g, card_filter, Nat.divisors_prime_pow Nat.prime_three, sum_map, sum_range_succ']
  simp [pow_succ, Nat.mul_mod_left]

/-- 3 で割って 2 余る数 q について，qⁱ を 3 で割った余りは i が偶数なら 1，奇数なら 2。 -/
theorem pow_mod_three {q : ℕ} (hq : q % 3 = 2) (i : ℕ) :
    q ^ i % 3 = if Even i then 1 else 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]
    by_cases h : Even i <;> simp [h, Nat.even_add_one]

/-- 3 で割って 2 余る素数 q について，q^b の約数 1, q, …, q^b はどれも 3 の倍数でないので
f(q^b) + g(q^b) = b + 1。 -/
theorem f_add_g_prime_pow {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) (b : ℕ) :
    f (q ^ b) + g (q ^ b) = b + 1 := by
  rw [f, g, card_filter, card_filter, ← sum_add_distrib, Nat.divisors_prime_pow hq, sum_map]
  trans ∑ _i ∈ range (b + 1), 1
  · refine sum_congr rfl fun i _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, pow_mod_three hq2]
    split_ifs <;> simp_all
  · simp

/-- 3 で割って 2 余る素数 q について，f(q^b) − g(q^b) は b が偶数なら 1，奇数なら 0。 -/
theorem f_sub_g_prime_pow {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) (b : ℕ) :
    (f (q ^ b) : ℤ) - g (q ^ b) = if Even b then 1 else 0 := by
  rw [f, g, natCast_card_filter, natCast_card_filter, ← sum_sub_distrib,
    Nat.divisors_prime_pow hq, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have : ∀ i ∈ range (b + 1), ((if q ^ i % 3 = 1 then 1 else 0) - if q ^ i % 3 = 2 then 1 else 0)
      = (-1 : ℤ) ^ i := by
    intro i _
    rw [pow_mod_three hq2]
    by_cases h : Even i
    · simp [h, h.neg_one_pow]
    · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]
  rw [sum_congr rfl this, neg_one_geom_sum]
  by_cases h : Even b <;> simp [h, Nat.even_add_one]

/-- n の素因数を，3，3 で割って 1 余るもの，2 余るものに分けて，n = 3^c·A·B と表す。
A の素因数はすべて 3 で割って 1 余り，B の素因数はすべて 2 余る。 -/
theorem exists_three_pow_mul {n : ℕ} (hn : 0 < n) :
    ∃ c A B, n = 3 ^ c * (A * B) ∧ 0 < A ∧ 0 < B ∧ (∀ p, p.Prime → p ∣ A → p % 3 = 1) ∧
      (∀ p, p.Prime → p ∣ B → p % 3 = 2) := by
  induction n using induction_on_primes with
  | zero => exact absurd hn (lt_irrefl 0)
  | one =>
    exact ⟨0, 1, 1, rfl, one_pos, one_pos, fun p hp h ↦ absurd (Nat.le_of_dvd one_pos h)
      (not_le.2 hp.one_lt), fun p hp h ↦ absurd (Nat.le_of_dvd one_pos h) (not_le.2 hp.one_lt)⟩
  | prime_mul p a hp ih =>
    obtain ⟨c, A, B, rfl, hA, hB, hA1, hB2⟩ := ih (Nat.pos_of_mul_pos_left hn)
    rcases mod_three_cases p with h | h | h
    · -- p = 3
      have h3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
        (Nat.dvd_of_mod_eq_zero h)).symm
      exact ⟨c + 1, A, B, by rw [h3]; ring, hA, hB, hA1, hB2⟩
    · -- p ≡ 1：A に入れる
      refine ⟨c, p * A, B, by ring, Nat.mul_pos hp.pos hA, hB, fun r hr hrA ↦ ?_, hB2⟩
      rcases (Nat.Prime.dvd_mul hr).1 hrA with hrp | hrA
      · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).1 hrp]
      · exact hA1 r hr hrA
    · -- p ≡ 2：B に入れる
      refine ⟨c, A, p * B, by ring, hA, Nat.mul_pos hp.pos hB, hA1, fun r hr hrB ↦ ?_⟩
      rcases (Nat.Prime.dvd_mul hr).1 hrB with hrp | hrB
      · rwa [(Nat.prime_dvd_prime_iff_eq hr hp).1 hrp]
      · exact hB2 r hr hrB

/-- n = 3^c·A·B のとき f(n) = d(A)·f(B)，g(n) = d(A)·g(B)（d(A) は A の約数の個数）。
n の約数で 3 の倍数でないものは A の約数と B の約数の積で，A の約数は 3 で割って 1 余るから。 -/
theorem f_g_eq_mul {c A B : ℕ} (hA : 0 < A)
    (hA1 : ∀ p, p.Prime → p ∣ A → p % 3 = 1) (hB2 : ∀ p, p.Prime → p ∣ B → p % 3 = 2) :
    f (3 ^ c * (A * B)) = #A.divisors * f B ∧ g (3 ^ c * (A * B)) = #A.divisors * g B := by
  have hAB : A.Coprime B := Nat.coprime_of_dvd fun p hp hpA hpB ↦ by
    have h1 := hA1 p hp hpA
    have h2 := hB2 p hp hpB
    omega
  have h3 : (3 ^ c).Coprime (A * B) := by
    refine Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 ?_)
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
    · exact absurd (hA1 3 Nat.prime_three h) (by norm_num)
    · exact absurd (hB2 3 Nat.prime_three h) (by norm_num)
  rw [f_mul h3, g_mul h3, f_mul hAB, g_mul hAB, f_three_pow, g_three_pow,
    f_of_forall_one hA hA1, g_of_forall_one hA hA1]
  constructor <;> ring

/-- B の素因数がすべて 3 で割って 2 余るとき，f(B) − g(B) は 0 または 1。
B を互いに素な素数冪の積に分けて帰納法で示す。 -/
theorem f_sub_g_eq_zero_or_one {B : ℕ} (hB : 0 < B) (hB2 : ∀ p, p.Prime → p ∣ B → p % 3 = 2) :
    (f B : ℤ) - g B = 0 ∨ (f B : ℤ) - g B = 1 := by
  induction B using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hB (lt_irrefl 0)
  | one => right; decide
  | prime_pow q b hq hb =>
    -- B = q^b：b が偶数なら 1，奇数なら 0
    rw [f_sub_g_prime_pow hq (hB2 q hq (dvd_pow_self q hb.ne'))]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  | coprime B₁ B₂ _ _ h ih₁ ih₂ =>
    -- (f − g)(B₁B₂) = (f − g)(B₁)·(f − g)(B₂)
    rw [f_sub_g_mul h]
    have h₁ := ih₁ (Nat.pos_of_mul_pos_right hB) fun p hp hpB ↦ hB2 p hp (dvd_mul_of_dvd_left hpB _)
    have h₂ := ih₂ (Nat.pos_of_mul_pos_left hB) fun p hp hpB ↦ hB2 p hp (dvd_mul_of_dvd_right hpB _)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂]

/-- (2) f(n) ≥ g(n)。 -/
theorem part2 (n : ℕ) (hn : 0 < n) : g n ≤ f n := by
  obtain ⟨c, A, B, rfl, hA, hB, hA1, hB2⟩ := exists_three_pow_mul hn
  obtain ⟨hf, hg⟩ := f_g_eq_mul (c := c) hA hA1 hB2
  have h := f_sub_g_eq_zero_or_one hB hB2
  rw [hf, hg]
  exact Nat.mul_le_mul_left _ (by omega)

/-- d(A)·g(B) = 15 かつ f(B) − g(B) が 0 または 1 なら，d(A)·f(B) は 15, 16, 18, 20, 30 の
いずれか。f(B) = g(B) なら 15，f(B) = g(B) + 1 なら 15 + d(A) で，d(A) は 15 の約数 1, 3, 5, 15。 -/
theorem mul_mem_of_mul_eq {m x y : ℕ} (h : m * y = 15)
    (hxy : (x : ℤ) - y = 0 ∨ (x : ℤ) - y = 1) : m * x ∈ ({15, 16, 18, 20, 30} : Set ℕ) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hm : m ≤ 15 := Nat.le_of_dvd (by norm_num) ⟨y, h.symm⟩
  rcases hxy with hxy | hxy
  · -- f(B) = g(B) なら f(n) = g(n) = 15
    left
    rw [show x = y by omega, h]
  · -- f(B) = g(B) + 1 なら f(n) = 15 + d(A)
    rw [show x = y + 1 by omega]
    interval_cases m <;> omega

/-- 素数 p について，p^a の約数の個数は a + 1。 -/
theorem card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : #(p ^ a).divisors = a + 1 := by
  rw [Nat.divisors_prime_pow hp, card_map, card_range]

/-- n = 7^a·2^b では f(n) = (a + 1)·(b/2 + 1)，g(n) = (a + 1)·((b + 1)/2)。
7 は 3 で割って 1 余り，2 は 2 余る（/ は切り捨ての割り算）。 -/
theorem f_g_seven_two (a b : ℕ) :
    f (3 ^ 0 * (7 ^ a * 2 ^ b)) = (a + 1) * (b / 2 + 1) ∧
      g (3 ^ 0 * (7 ^ a * 2 ^ b)) = (a + 1) * ((b + 1) / 2) := by
  have h7 : ∀ p, p.Prime → p ∣ 7 ^ a → p % 3 = 1 := fun p hp h ↦ by
    rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h)]
  have h2 : ∀ p, p.Prime → p ∣ 2 ^ b → p % 3 = 2 := fun p hp h ↦ by
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)]
  obtain ⟨hf, hg⟩ := f_g_eq_mul (c := 0) (by positivity) h7 h2
  rw [hf, hg, card_divisors_prime_pow (by norm_num)]
  have hadd := f_add_g_prime_pow Nat.prime_two (by norm_num) b
  have hsub := f_sub_g_prime_pow Nat.prime_two (by norm_num) b
  rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte] at hsub
    constructor <;> congr 1 <;> omega
  · simp only [Nat.not_even_iff_odd.2 ⟨k, rfl⟩, ↓reduceIte] at hsub
    constructor <;> congr 1 <;> omega

/-- 15, 16, 18, 20, 30 はそれぞれ n = 2^29, 2^30, 7²·2¹⁰, 7⁴·2⁶, 7¹⁴·2² で，g(n) = 15 となる
f(n) の値として実現される。 -/
theorem exists_of_mem {v : ℕ} (hv : v ∈ ({15, 16, 18, 20, 30} : Set ℕ)) :
    ∃ n, 0 < n ∧ g n = 15 ∧ f n = v := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hf, hg⟩ := f_g_seven_two 0 29
    exact ⟨_, by positivity, hg, hf⟩
  · obtain ⟨hf, hg⟩ := f_g_seven_two 0 30
    exact ⟨_, by positivity, hg, hf⟩
  · obtain ⟨hf, hg⟩ := f_g_seven_two 2 10
    exact ⟨_, by positivity, hg, hf⟩
  · obtain ⟨hf, hg⟩ := f_g_seven_two 4 6
    exact ⟨_, by positivity, hg, hf⟩
  · obtain ⟨hf, hg⟩ := f_g_seven_two 14 2
    exact ⟨_, by positivity, hg, hf⟩

/-- (3) g(n) = 15 のとき f(n) のとりうる値は 15, 16, 18, 20, 30。 -/
theorem part3 (v : ℕ) :
    (∃ n, 0 < n ∧ g n = 15 ∧ f n = v) ↔ v ∈ ({15, 16, 18, 20, 30} : Set ℕ) := by
  constructor
  · rintro ⟨n, hn, hg, rfl⟩
    obtain ⟨c, A, B, rfl, hA, hB, hA1, hB2⟩ := exists_three_pow_mul hn
    obtain ⟨hf', hg'⟩ := f_g_eq_mul (c := c) hA hA1 hB2
    rw [hg'] at hg
    rw [hf']
    exact mul_mem_of_mul_eq hg (f_sub_g_eq_zero_or_one hB hB2)
  · exact exists_of_mem

/-! ### 別解（3 を法とする指標）

χ(d) を 3 で割って 1 余れば 1，2 余れば -1，3 の倍数なら 0 とすると，
H(n) = Σ_{d ∣ n} χ(d) = f(n) − g(n) はディリクレ積として乗法的になる。 -/

namespace Alt.Character

/-- 0 の冪の和 Σ_{i ≤ k} 0ⁱ = 1。 -/
theorem sum_zero_pow (k : ℕ) : ∑ i ∈ range (k + 1), (0 : ℤ) ^ i = 1 := by
  rw [sum_range_succ']
  simp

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

/-- (2) 別解（3 を法とする指標）：f(n) ≥ g(n)。 -/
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

/-- (3) 別解（3 を法とする指標）：g(n) = 15 のとき f(n) のとりうる値は 15, 16, 18, 20, 30。 -/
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

end Alt.Character

/-! ### 別解（母関数）

B = q₁^{b₁}⋯q_m^{b_m} に対し F(x) = (1 + x + ⋯ + x^{b₁})⋯(1 + x + ⋯ + x^{b_m}) を展開すると，
B の約数 q₁^{β₁}⋯q_m^{β_m} に項 x^{β₁+⋯+β_m} が1つずつ対応する。約数が 3 で割って 1 余るのは
β₁ + ⋯ + β_m が偶数のときなので f(B) − g(B) = F(−1) で，F(−1) は 0 または 1。 -/

namespace Alt.GeneratingFunction

open Polynomial
open scoped ArithmeticFunction.Omega

/-- 素因数がすべて 3 で割って 2 余る正の整数 d を 3 で割った余りは，d の素因数の個数
（重複を含む）Ω(d) が偶数なら 1，奇数なら 2。 -/
theorem mod_three_eq {d : ℕ} (hd : d ≠ 0) (h : ∀ p, p.Prime → p ∣ d → p % 3 = 2) :
    d % 3 = if Even (Ω d) then 1 else 2 := by
  induction d using induction_on_primes with
  | zero => exact absurd rfl hd
  | one => simp
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := right_ne_zero_of_mul hd
    have hpa := ih ha fun r hr hra ↦ h r hr (dvd_mul_of_dvd_right hra p)
    rw [Nat.mul_mod, h p hp (dvd_mul_right p a), hpa,
      ArithmeticFunction.cardFactors_mul hp.ne_zero ha,
      ArithmeticFunction.cardFactors_apply_prime hp]
    by_cases he : Even (Ω a) <;> simp [he, Nat.even_add_one, add_comm 1]

/-- F(x) の展開：Σ_{d ∣ B} x^{Ω(d)} = Π_{q ∣ B} (1 + x + ⋯ + x^{b_q})
（b_q は B の素因数分解での q の指数）。 -/
theorem sum_divisors_X_pow {B : ℕ} (hB : B ≠ 0) :
    ∑ d ∈ B.divisors, (X : ℤ[X]) ^ Ω d =
      ∏ q ∈ B.primeFactors, ∑ i ∈ range (B.factorization q + 1), X ^ i := by
  rw [Nat.multiplicative_factorization (fun n ↦ ∑ d ∈ n.divisors, (X : ℤ[X]) ^ Ω d) ?_ ?_ hB]
  · rw [Finsupp.prod, Nat.support_factorization]
    refine prod_congr rfl fun q hq ↦ ?_
    have hq' := Nat.prime_of_mem_primeFactors hq
    rw [Nat.divisors_prime_pow hq', sum_map]
    exact sum_congr rfl fun i _ ↦ by
      rw [Function.Embedding.coeFn_mk, ArithmeticFunction.cardFactors_apply_prime_pow hq']
  · intro m k h
    rw [sum_divisors_mul h, sum_mul_sum]
    refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ ?_
    rw [ArithmeticFunction.cardFactors_mul (Nat.pos_of_mem_divisors ha).ne'
      (Nat.pos_of_mem_divisors hb).ne', pow_add]
  · simp

/-- f(B) − g(B) = F(−1)：B の約数 d ごとに，3 で割って 1 余れば +1，2 余れば −1 を数える。 -/
theorem f_sub_g_eq_eval {B : ℕ} (hB : 0 < B) (hB2 : ∀ p, p.Prime → p ∣ B → p % 3 = 2) :
    (f B : ℤ) - g B =
      (∏ q ∈ B.primeFactors, ∑ i ∈ range (B.factorization q + 1), (X : ℤ[X]) ^ i).eval (-1) := by
  rw [← sum_divisors_X_pow hB.ne', eval_finsetSum, f, g, natCast_card_filter,
    natCast_card_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [eval_pow, eval_X, mod_three_eq (Nat.pos_of_mem_divisors hd).ne'
    fun p hp hpd ↦ hB2 p hp (hpd.trans (Nat.dvd_of_mem_divisors hd))]
  by_cases h : Even (Ω d)
  · simp [h, h.neg_one_pow]
  · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

/-- F(−1) の各因数 1 − 1 + ⋯ + (−1)^{b_q} は b_q が偶数なら 1，奇数なら 0 なので，
F(−1) は 0 または 1。 -/
theorem eval_neg_one (B : ℕ) :
    (∏ q ∈ B.primeFactors, ∑ i ∈ range (B.factorization q + 1), (X : ℤ[X]) ^ i).eval (-1) = 0 ∨
      (∏ q ∈ B.primeFactors,
        ∑ i ∈ range (B.factorization q + 1), (X : ℤ[X]) ^ i).eval (-1) = 1 := by
  rw [eval_prod]
  refine prod_induction _ (fun v ↦ v = 0 ∨ v = 1) ?_ (Or.inr rfl) fun q _ ↦ ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · simp only [eval_finsetSum, eval_pow, eval_X, neg_one_geom_sum]
    split_ifs <;> simp

/-- B の素因数がすべて 3 で割って 2 余るとき，f(B) − g(B) = F(−1) は 0 または 1。 -/
theorem f_sub_g_eq_zero_or_one {B : ℕ} (hB : 0 < B) (hB2 : ∀ p, p.Prime → p ∣ B → p % 3 = 2) :
    (f B : ℤ) - g B = 0 ∨ (f B : ℤ) - g B = 1 := by
  rw [f_sub_g_eq_eval hB hB2]
  exact eval_neg_one B

/-- (2) 別解（母関数）：f(n) ≥ g(n)。 -/
theorem part2 (n : ℕ) (hn : 0 < n) : g n ≤ f n := by
  obtain ⟨c, A, B, rfl, hA, hB, hA1, hB2⟩ := exists_three_pow_mul hn
  obtain ⟨hf, hg⟩ := f_g_eq_mul (c := c) hA hA1 hB2
  have h := f_sub_g_eq_zero_or_one hB hB2
  rw [hf, hg]
  exact Nat.mul_le_mul_left _ (by omega)

/-- (3) 別解（母関数）：g(n) = 15 のとき f(n) のとりうる値は 15, 16, 18, 20, 30。 -/
theorem part3 (v : ℕ) :
    (∃ n, 0 < n ∧ g n = 15 ∧ f n = v) ↔ v ∈ ({15, 16, 18, 20, 30} : Set ℕ) := by
  constructor
  · rintro ⟨n, hn, hg, rfl⟩
    obtain ⟨c, A, B, rfl, hA, hB, hA1, hB2⟩ := exists_three_pow_mul hn
    obtain ⟨hf', hg'⟩ := f_g_eq_mul (c := c) hA hA1 hB2
    rw [hg'] at hg
    rw [hf']
    exact mul_mem_of_mul_eq hg (f_sub_g_eq_zero_or_one hB hB2)
  · exact exists_of_mem

end Alt.GeneratingFunction

/-! ### 別解（対合）

B = q₁^{b₁}⋯q_m^{b_m} の約数 d = q₁^{β₁}⋯q_m^{β_m} が 3 で割って 1 余るのは
β₁ + ⋯ + β_m が偶数のとき。
* 奇数の指数 b₁ があれば，β₁ の偶奇を入れ替える対応（β₁ が偶数なら q₁ を掛け，奇数なら q₁ で割る）で
  3 で割って 1 余る約数と 2 余る約数がちょうど半分ずつになり，f(B) = g(B)。
* 指数がすべて偶数なら，素数冪を1つずつ掛ける帰納法で f(B) = g(B) + 1。 -/

namespace Alt.Involution

/-- d の素因数分解での q の指数が偶数なら q を掛け，奇数なら q で割る対応。 -/
def toggle (q d : ℕ) : ℕ := if Even (d.factorization q) then d * q else d / q

/-- d に素数 q を掛けると q の指数は 1 増える。 -/
theorem factorization_mul_self {q d : ℕ} (hq : q.Prime) (hd : d ≠ 0) :
    (d * q).factorization q = d.factorization q + 1 := by
  rw [Nat.factorization_mul hd hq.ne_zero, Finsupp.add_apply, hq.factorization_self]

/-- d の q の指数が奇数なら，d は q で割り切れ，d/q の q の指数は 1 減って偶数。 -/
theorem div_spec {q d : ℕ} (hq : q.Prime) (hd : d ≠ 0) (he : ¬Even (d.factorization q)) :
    d / q * q = d ∧ d / q ≠ 0 ∧ Even ((d / q).factorization q) := by
  have hqd : q ∣ d := (hq.dvd_iff_one_le_factorization hd).2 <| by
    rcases Nat.eq_zero_or_pos (d.factorization q) with h | h
    · exact absurd (h ▸ Even.zero) he
    · exact h
  have hdq : d / q * q = d := Nat.div_mul_cancel hqd
  have hdq0 : d / q ≠ 0 := fun h ↦ hd (by rw [← hdq, h, zero_mul])
  refine ⟨hdq, hdq0, ?_⟩
  have := congrArg (fun n ↦ n.factorization q) hdq
  simp only [factorization_mul_self hq hdq0] at this
  rw [← this, Nat.even_add_one] at he
  exact not_not.1 he

/-- 対応を2回続けると元に戻る。 -/
theorem toggle_toggle {q d : ℕ} (hq : q.Prime) (hd : d ≠ 0) : toggle q (toggle q d) = d := by
  by_cases he : Even (d.factorization q)
  · -- d の指数が偶数のとき，toggle(d) = dq の指数は奇数なので q で割って戻る
    have he' : ¬Even ((d * q).factorization q) := by
      rw [factorization_mul_self hq hd, Nat.even_add_one, not_not]
      exact he
    simp only [toggle, he, he', ↓reduceIte, Nat.mul_div_cancel _ hq.pos]
  · -- d の指数が奇数のとき，toggle(d) = d/q の指数は偶数なので q を掛けて戻る
    obtain ⟨hdq, -, he'⟩ := div_spec hq hd he
    simp only [toggle, he, he', ↓reduceIte, hdq]

/-- B の q の指数が奇数なら，B の約数 d に対し toggle(d) も B の約数。 -/
theorem toggle_mem_divisors {q B d : ℕ} (hq : q.Prime) (hB : Odd (B.factorization q))
    (hd : d ∈ B.divisors) : toggle q d ∈ B.divisors := by
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  obtain ⟨hdB, hB0⟩ := Nat.mem_divisors.1 hd
  rw [Nat.mem_divisors]
  refine ⟨?_, hB0⟩
  by_cases he : Even (d.factorization q)
  · -- d の指数 β は偶数で b は奇数なので β < b，B = dk と書くと q ∣ k
    obtain ⟨k, rfl⟩ := hdB
    have hk : k ≠ 0 := right_ne_zero_of_mul hB0
    have hfac : (d * k).factorization q = d.factorization q + k.factorization q := by
      rw [Nat.factorization_mul hd0 hk, Finsupp.add_apply]
    have hkq : q ∣ k := (hq.dvd_iff_one_le_factorization hk).2 <| by
      rcases Nat.eq_zero_or_pos (k.factorization q) with h0 | h0
      · rw [hfac, h0, add_zero] at hB
        exact absurd he (Nat.not_even_iff_odd.2 hB)
      · exact h0
    simp only [toggle, he, ↓reduceIte]
    exact Nat.mul_dvd_mul_left d hkq
  · -- d の指数が奇数なら toggle(d) = d/q は d の約数
    obtain ⟨hdq, -, -⟩ := div_spec hq hd0 he
    simp only [toggle, he, ↓reduceIte]
    exact (Dvd.intro _ hdq).trans hdB

/-- 3 で割って 2 余る q について，d と toggle(d) の一方は他方の q 倍なので，
3 で割った余りの 1 と 2 が入れ替わる。 -/
theorem toggle_mod_three {q d : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2) (hd : d ≠ 0) :
    (d % 3 = 1 → toggle q d % 3 = 2) ∧ (d % 3 = 2 → toggle q d % 3 = 1) := by
  by_cases he : Even (d.factorization q)
  · simp only [toggle, he, ↓reduceIte, Nat.mul_mod d, hq2]
    constructor <;> intro h' <;> rw [h']
  · obtain ⟨hdq, -, -⟩ := div_spec hq hd he
    simp only [toggle, he, ↓reduceIte]
    generalize d / q = e at hdq ⊢
    subst hdq
    rw [Nat.mul_mod e, hq2]
    rcases mod_three_cases e with h' | h' | h' <;> simp [h']

/-- B の素因数分解に奇数の指数をもつ素数 q（3 で割って 2 余る）があれば，対応 toggle によって
3 で割って 1 余る約数と 2 余る約数が1対1に対応し，f(B) = g(B)。 -/
theorem f_eq_g_of_odd {q B : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2)
    (hB : Odd (B.factorization q)) : f B = g B := by
  refine card_nbij' (toggle q) (toggle q) ?_ ?_ ?_ ?_
  · intro d hd
    rw [coe_filter] at hd ⊢
    exact ⟨toggle_mem_divisors hq hB hd.1,
      (toggle_mod_three hq hq2 (Nat.pos_of_mem_divisors hd.1).ne').1 hd.2⟩
  · intro d hd
    rw [coe_filter] at hd ⊢
    exact ⟨toggle_mem_divisors hq hB hd.1,
      (toggle_mod_three hq hq2 (Nat.pos_of_mem_divisors hd.1).ne').2 hd.2⟩
  · intro d hd
    exact toggle_toggle hq (Nat.pos_of_mem_divisors (mem_filter.1 hd).1).ne'
  · intro d hd
    exact toggle_toggle hq (Nat.pos_of_mem_divisors (mem_filter.1 hd).1).ne'

/-- 互いに素な B₁，B₂ について，B₁B₂ の素因数分解の指数がすべて偶数なら，B₁ の指数もすべて偶数
（B₁ の素因数は B₂ に現れないので，B₁ の指数は B₁B₂ の指数と等しい）。 -/
theorem even_factorization_left {B₁ B₂ : ℕ} (h : B₁.Coprime B₂)
    (heven : ∀ p, Even ((B₁ * B₂).factorization p)) (p : ℕ) : Even (B₁.factorization p) := by
  by_cases hp : B₁.factorization p = 0
  · rw [hp]
    exact Even.zero
  have hp2 : B₂.factorization p = 0 := by
    by_contra hp'
    have hp₁ : p ∈ B₁.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.2 hp
    have hp₂ : p ∈ B₂.primeFactors := by
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.2 hp'
    exact Finset.disjoint_left.1 h.disjoint_primeFactors hp₁ hp₂
  have := heven p
  rwa [Nat.factorization_mul_of_coprime h, Finsupp.add_apply, hp2, add_zero] at this

/-- B の素因数がすべて 3 で割って 2 余り，その指数がすべて偶数なら f(B) = g(B) + 1。
指数 2k の素数冪を掛けると，偶数個 N + 1，奇数個 N から偶数個 (N + 1)(k + 1) + Nk，
奇数個 N(k + 1) + (N + 1)k になるので，差は 1 のまま。 -/
theorem f_eq_g_add_one_of_even {B : ℕ} (hB : 0 < B) (hB2 : ∀ p, p.Prime → p ∣ B → p % 3 = 2)
    (heven : ∀ p, Even (B.factorization p)) : f B = g B + 1 := by
  induction B using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hB (lt_irrefl 0)
  | one => decide
  | prime_pow q b hq hb =>
    have hbe : Even b := by simpa [hq.factorization_pow] using heven q
    have h := f_sub_g_prime_pow hq (hB2 q hq (dvd_pow_self q hb.ne')) b
    simp only [hbe, ↓reduceIte] at h
    omega
  | coprime B₁ B₂ _ _ h ih₁ ih₂ =>
    have hB₁ : 0 < B₁ := Nat.pos_of_mul_pos_right hB
    have hB₂ : 0 < B₂ := Nat.pos_of_mul_pos_left hB
    have heven₂ : ∀ p, Even ((B₂ * B₁).factorization p) := by rwa [mul_comm]
    have h₁ := ih₁ hB₁ (fun p hp hpB ↦ hB2 p hp (dvd_mul_of_dvd_left hpB _))
      (even_factorization_left h heven)
    have h₂ := ih₂ hB₂ (fun p hp hpB ↦ hB2 p hp (dvd_mul_of_dvd_right hpB _))
      (even_factorization_left h.symm heven₂)
    rw [f_mul h, g_mul h, h₁, h₂]
    ring

/-- B の素因数がすべて 3 で割って 2 余るとき，f(B) − g(B) は 0 または 1。 -/
theorem f_sub_g_eq_zero_or_one {B : ℕ} (hB : 0 < B) (hB2 : ∀ p, p.Prime → p ∣ B → p % 3 = 2) :
    (f B : ℤ) - g B = 0 ∨ (f B : ℤ) - g B = 1 := by
  by_cases h : ∃ q, Odd (B.factorization q)
  · -- 奇数の指数があるとき
    obtain ⟨q, hq⟩ := h
    have hq0 : B.factorization q ≠ 0 := fun h0 ↦ by simp [h0] at hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization B ▸
      Finsupp.mem_support_iff.2 hq0)
    have hqB : q ∣ B := (hqp.dvd_iff_one_le_factorization hB.ne').2 (Nat.pos_of_ne_zero hq0)
    left
    rw [f_eq_g_of_odd hqp (hB2 q hqp hqB) hq, sub_self]
  · -- 指数がすべて偶数のとき
    push Not at h
    right
    rw [f_eq_g_add_one_of_even hB hB2 h]
    push_cast
    ring

/-- (2) 別解（対合）：f(n) ≥ g(n)。 -/
theorem part2 (n : ℕ) (hn : 0 < n) : g n ≤ f n := by
  obtain ⟨c, A, B, rfl, hA, hB, hA1, hB2⟩ := exists_three_pow_mul hn
  obtain ⟨hf, hg⟩ := f_g_eq_mul (c := c) hA hA1 hB2
  have h := f_sub_g_eq_zero_or_one hB hB2
  rw [hf, hg]
  exact Nat.mul_le_mul_left _ (by omega)

/-- (3) 別解（対合）：g(n) = 15 のとき f(n) のとりうる値は 15, 16, 18, 20, 30。 -/
theorem part3 (v : ℕ) :
    (∃ n, 0 < n ∧ g n = 15 ∧ f n = v) ↔ v ∈ ({15, 16, 18, 20, 30} : Set ℕ) := by
  constructor
  · rintro ⟨n, hn, hg, rfl⟩
    obtain ⟨c, A, B, rfl, hA, hB, hA1, hB2⟩ := exists_three_pow_mul hn
    obtain ⟨hf', hg'⟩ := f_g_eq_mul (c := c) hA hA1 hB2
    rw [hg'] at hg
    rw [hf']
    exact mul_mem_of_mul_eq hg (f_sub_g_eq_zero_or_one hB hB2)
  · exact exists_of_mem

end Alt.Involution

end NyushiMath.Tokyo.Y2026.Science.Problem06
