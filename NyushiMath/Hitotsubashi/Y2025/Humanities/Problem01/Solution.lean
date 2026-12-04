module

public import Mathlib

/-!
# 一橋大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem01

/-- n の正の約数の個数 d(n)。 -/
def d (n : ℕ) : ℕ := n.divisors.card

/-- f(n) = d(n)/√n。 -/
noncomputable def f (n : ℕ) : ℝ := d n / √n

/-- 素数 p について d(p^k) = k + 1。 -/
theorem d_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : d (p ^ k) = k + 1 := by
  rw [d, ← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

/-- a, b が互いに素ならば d(ab) = d(a) d(b)。 -/
theorem d_mul {a b : ℕ} (h : a.Coprime b) : d (a * b) = d a * d b :=
  Nat.Coprime.card_divisors_mul h

/-- f(n)² = d(n)²/n。 -/
theorem f_sq (n : ℕ) : f n ^ 2 = (d n : ℝ) ^ 2 / n := by
  rw [f, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- f(n) ≥ 0。 -/
theorem f_nonneg (n : ℕ) : 0 ≤ f n := div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- 正の整数 a, b について f(a) ≤ f(b) ⟺ d(a)² b ≤ d(b)² a。 -/
theorem f_le_f_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    f a ≤ f b ↔ d a ^ 2 * b ≤ d b ^ 2 * a := by
  rw [← pow_le_pow_iff_left₀ (f_nonneg a) (f_nonneg b) two_ne_zero, f_sq, f_sq,
    div_le_div_iff₀ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

/-- 正の整数 a, b について f(a) = f(b) ⟺ d(a)² b = d(b)² a。 -/
theorem f_eq_f_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    f a = f b ↔ d a ^ 2 * b = d b ^ 2 * a := by
  rw [← pow_left_inj₀ (f_nonneg a) (f_nonneg b) two_ne_zero, f_sq, f_sq,
    div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

/-- d(2025) = 15（2025 = 3⁴·5²）。 -/
theorem d_2025 : d 2025 = 15 := by
  rw [show 2025 = 3 ^ 4 * 5 ^ 2 by norm_num, d_mul (by norm_num), d_prime_pow Nat.prime_three,
    d_prime_pow (by norm_num)]

/-- (1) f(2025) = 1/3。 -/
theorem part1 : f 2025 = 1 / 3 := by
  rw [f, d_2025, show ((2025 : ℕ) : ℝ) = 45 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- f(p^k) ≤ f(p^(k+1)) ⟺ (k+1)² p ≤ (k+2)²。 -/
theorem f_pow_le_iff {p k : ℕ} (hp : p.Prime) :
    f (p ^ k) ≤ f (p ^ (k + 1)) ↔ (k + 1) ^ 2 * p ≤ (k + 2) ^ 2 := by
  rw [f_le_f_iff (pow_pos hp.pos _) (pow_pos hp.pos _), d_prime_pow hp, d_prime_pow hp,
    show (k + 1) ^ 2 * p ^ (k + 1) = p ^ k * ((k + 1) ^ 2 * p) by ring,
    show (k + 1 + 1) ^ 2 * p ^ k = p ^ k * (k + 2) ^ 2 by ring,
    Nat.mul_le_mul_left_iff (pow_pos hp.pos _)]

/-- 素数 p と正の整数 k について (k+1)² p ≤ (k+2)² ⟺ (p, k) = (2, 1)。 -/
theorem sq_mul_le_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (k + 1) ^ 2 * p ≤ (k + 2) ^ 2 ↔ p = 2 ∧ k = 1 := by
  constructor
  · intro h
    rcases hp.eq_two_or_odd' with rfl | hodd
    · refine ⟨rfl, ?_⟩
      nlinarith
    · have h2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
      have : 3 ≤ p := by have := hp.two_le; omega
      nlinarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- (2) 素数 p と正の整数 k で f(p^k) ≤ f(p^(k+1)) を満たすのは (p, k) = (2, 1) のときだけ。 -/
theorem part2 (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    f (p ^ k) ≤ f (p ^ (k + 1)) ↔ p = 2 ∧ k = 1 := by
  rw [f_pow_le_iff hp, sq_mul_le_iff hp hk]

/-- d(12) = 6。 -/
theorem d_12 : d 12 = 6 := by decide

/-- f(12) = √3。 -/
theorem f_12 : f 12 = √3 := by
  rw [← Real.sqrt_sq (f_nonneg 12), f_sq, d_12]
  norm_num

/-- a ≥ 3 のとき 4(a+1)² < 9·2^a。 -/
theorem four_mul_sq_lt {a : ℕ} (ha : 3 ≤ a) : 4 * (a + 1) ^ 2 < 9 * 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih => rw [pow_succ 2 a]; nlinarith

/-- f(2^a)² ≤ f(2²)² = 9/4，すなわち 4(a+1)² ≤ 9·2^a で，等号は a = 2 のときだけ。 -/
theorem two_pow_bound (a : ℕ) :
    4 * (a + 1) ^ 2 ≤ 9 * 2 ^ a ∧ (4 * (a + 1) ^ 2 = 9 * 2 ^ a ↔ a = 2) := by
  rcases lt_or_ge a 3 with h | h
  · interval_cases a <;> norm_num
  · have := four_mul_sq_lt h
    exact ⟨this.le, by omega⟩

/-- b ≥ 2 のとき 3(b+1)² < 4·3^b。 -/
theorem three_mul_sq_lt {b : ℕ} (hb : 2 ≤ b) : 3 * (b + 1) ^ 2 < 4 * 3 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => rw [pow_succ 3 b]; nlinarith

/-- f(3^b)² ≤ f(3)² = 4/3，すなわち 3(b+1)² ≤ 4·3^b で，等号は b = 1 のときだけ。 -/
theorem three_pow_bound (b : ℕ) :
    3 * (b + 1) ^ 2 ≤ 4 * 3 ^ b ∧ (3 * (b + 1) ^ 2 = 4 * 3 ^ b ↔ b = 1) := by
  rcases lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · have := three_mul_sq_lt h
    exact ⟨this.le, by omega⟩

/-- p ≥ 5，e ≥ 1 のとき (e+1)² < p^e，すなわち f(p^e) < 1。 -/
theorem sq_lt_pow {p e : ℕ} (hp : 5 ≤ p) (he : 1 ≤ e) : (e + 1) ^ 2 < p ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num; omega
  | succ e he ih => rw [pow_succ p e]; nlinarith

/-- m が 2 でも 3 でも割り切れない正の整数ならば d(m)² ≤ m で，等号は m = 1 のときだけ。 -/
theorem coprime_six_bound {m : ℕ} (hm : 0 < m) (h2 : ¬2 ∣ m) (h3 : ¬3 ∣ m) :
    d m ^ 2 ≤ m ∧ (d m ^ 2 = m ↔ m = 1) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hd : d m ^ 2 = ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ 2 := by
    rw [d, Nat.card_divisors hm0, Finset.prod_pow]
  have h5 : ∀ p ∈ m.primeFactors, 5 ≤ p := by
    intro p hpm
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hdvd := Nat.dvd_of_mem_primeFactors hpm
    have h2' : p ≠ 2 := by rintro rfl; exact h2 hdvd
    have h3' : p ≠ 3 := by rintro rfl; exact h3 hdvd
    have h4' : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    have := hp.two_le
    omega
  rcases m.primeFactors.eq_empty_or_nonempty with he | he
  · have : m = 1 := by
      rw [Nat.prod_primeFactors_pow_factorization hm0, he, Finset.prod_empty]
    subst this
    simp [d]
  · have hlt : d m ^ 2 < m := by
      rw [hd]
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm0]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by positivity) (fun p hp ↦ ?_) he
      exact sq_lt_pow (h5 p hp)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by simpa using hp)))
    refine ⟨hlt.le, ?_⟩
    constructor
    · intro h; omega
    · rintro rfl; simp at he

/-- 正の整数 x₁ ≤ y₁，x₂ ≤ y₂，x₃ ≤ y₃ について，x₁x₂x₃ = y₁y₂y₃ ならばすべて等号。 -/
theorem eq_of_mul_eq {x₁ x₂ x₃ y₁ y₂ y₃ : ℕ} (h₁ : x₁ ≤ y₁) (h₂ : x₂ ≤ y₂) (h₃ : x₃ ≤ y₃)
    (p₁ : 0 < x₁) (p₂ : 0 < x₂) (p₃ : 0 < x₃) (h : x₁ * x₂ * x₃ = y₁ * y₂ * y₃) :
    x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ := by
  have h₁₂ : x₁ * x₂ ≤ y₁ * y₂ := Nat.mul_le_mul h₁ h₂
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hne
  · have : x₁ * x₂ < y₁ * y₂ :=
      Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne h₁ hne) h₂ (p₂.trans_le h₂)
    have := Nat.mul_lt_mul_of_lt_of_le this h₃ (p₃.trans_le h₃)
    omega
  · have : x₁ * x₂ < y₁ * y₂ :=
      Nat.mul_lt_mul_of_le_of_lt h₁ (lt_of_le_of_ne h₂ hne) (p₁.trans_le h₁)
    have := Nat.mul_lt_mul_of_lt_of_le this h₃ (p₃.trans_le h₃)
    omega
  · have := Nat.mul_lt_mul_of_le_of_lt h₁₂ (lt_of_le_of_ne h₃ hne)
      (Nat.mul_pos (p₁.trans_le h₁) (p₂.trans_le h₂))
    omega

/-- n = 2^a 3^b m（m は 2 でも 3 でも割り切れない）と書くと f(n) = f(2^a) f(3^b) f(m) ≤ (3/2)(2/√3)·1
= √3，すなわち d(n)² ≤ 3n で，等号が成り立つのは n = 2²·3·1 = 12 のときだけ。 -/
theorem sq_d_le {n : ℕ} (hn : 0 < n) : d n ^ 2 ≤ 3 * n ∧ (d n ^ 2 = 3 * n → n = 12) := by
  obtain ⟨a, n', h2n', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by norm_num)
  have hn' : n' ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨b, m, h3m, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn' 3 (by norm_num)
  have h2m : ¬2 ∣ m := fun h ↦ h2n' (Dvd.dvd.mul_left h _)
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn')
  have hc₁ : (2 ^ a).Coprime (3 ^ b * m) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2n')
  have hc₂ : (3 ^ b).Coprime m :=
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3m)
  rw [d_mul hc₁, d_mul hc₂, d_prime_pow Nat.prime_two, d_prime_pow Nat.prime_three]
  obtain ⟨ha₁, ha₂⟩ := two_pow_bound a
  obtain ⟨hb₁, hb₂⟩ := three_pow_bound b
  obtain ⟨hm₁, hm₂⟩ := coprime_six_bound hm h2m h3m
  have hdm : 0 < d m := by
    rw [d]; exact Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hm.ne'⟩
  have key : 12 * ((a + 1) * ((b + 1) * d m)) ^ 2 =
      4 * (a + 1) ^ 2 * (3 * (b + 1) ^ 2) * d m ^ 2 := by
    ring
  have key' : 12 * (3 * (2 ^ a * (3 ^ b * m))) = 9 * 2 ^ a * (4 * 3 ^ b) * m := by ring
  have hle := Nat.mul_le_mul (Nat.mul_le_mul ha₁ hb₁) hm₁
  refine ⟨by linarith, fun h ↦ ?_⟩
  obtain ⟨e₁, e₂, e₃⟩ := eq_of_mul_eq ha₁ hb₁ hm₁ (by positivity) (by positivity) (by positivity)
    (by linarith)
  rw [ha₂.1 e₁, hb₂.1 e₂, hm₂.1 e₃]
  norm_num

/-- (3) 正の整数 n に対する f(n) の最大値は √3 で，最大となる n は 12 だけ。 -/
theorem part3 :
    IsGreatest (f '' {n | 0 < n}) √3 ∧ ∀ n, 0 < n → (f n = √3 ↔ n = 12) := by
  refine ⟨⟨⟨12, by norm_num, f_12⟩, ?_⟩, fun n hn ↦ ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    rw [← f_12, f_le_f_iff hn (by norm_num), d_12]
    have := (sq_d_le hn).1
    omega
  · rw [← f_12, f_eq_f_iff hn (by norm_num), d_12]
    constructor
    · intro h
      exact (sq_d_le hn).2 (by omega)
    · rintro rfl
      rfl

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem01
