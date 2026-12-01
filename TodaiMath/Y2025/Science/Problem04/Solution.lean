module

public import Mathlib

/-!
# 2025年度入試 理科 第4問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem04/README.md)

平方数（0 以上の整数の2乗）であることは `ℤ` 上の `IsSquare` で表す。

方針：f_a(n) = m² は (2n + 1 + 2m)(2n + 1 - 2m) = 4a + 1 と同値。n = m = a は常に解であり，
4a + 1 が素数なら因数分解はこれしかない。4a + 1 = pq（3 ≤ q ≤ p）と分解できれば，
n = (p + q - 2)/4, m = (p - q)/4 が n ≠ a なる別の解を与える。
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem04

/-- f_a(x) = x² + x - a。 -/
def f (a : ℕ) (x : ℤ) : ℤ := x ^ 2 + x - a

/-- f_a(n) が平方数となる正の整数 n の個数 N_a。 -/
noncomputable def N (a : ℕ) : ℕ := {n : ℕ | 0 < n ∧ IsSquare (f a n)}.ncard

/-- (1) f_a(n) が平方数ならば n ≤ a。 -/
theorem part1 (a n : ℕ) (ha : 0 < a) (hn : 0 < n) (h : IsSquare (f a n)) : n ≤ a := by
  by_contra! hlt
  obtain ⟨r, hr⟩ := h
  unfold f at hr
  -- n² < f_a(n) < (n + 1)² なので f_a(n) は平方数になりえない。
  have h₁ : (n : ℤ) ^ 2 < r ^ 2 := by nlinarith
  have h₂ : r ^ 2 < ((n : ℤ) + 1) ^ 2 := by nlinarith
  rw [sq_lt_sq, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)] at h₁
  rw [sq_lt_sq, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n + 1)] at h₂
  omega

/-- f_a(a) = a² は平方数。 -/
theorem isSquare_f_self (a : ℕ) : IsSquare (f a a) := ⟨a, by unfold f; ring⟩

/-- 4a + 1 が素数なら，f_a(n) が平方数となる正の整数 n は a に限る。 -/
theorem eq_of_prime (a n : ℕ) (hp : (4 * a + 1).Prime) (hn : 0 < n) (h : IsSquare (f a n)) :
    n = a := by
  obtain ⟨r, hr⟩ := h
  unfold f at hr
  -- m = |r| として (2n + 1 + 2m)(2n + 1 - 2m) = 4a + 1。
  set m := r.natAbs
  have hm : (m : ℤ) * m = r * r := Int.natAbs_mul_self' r
  have hlt : 2 * m < 2 * n + 1 := by
    have : ((m : ℤ)) ^ 2 < ((n : ℤ) + 1) ^ 2 := by nlinarith
    rw [sq_lt_sq, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at this
    omega
  have hfac : (2 * n + 1 + 2 * m) * (2 * n + 1 - 2 * m) = 4 * a + 1 := by
    zify [hlt.le]
    linear_combination 4 * hr - 4 * hm
  rw [← hfac, Nat.prime_mul_iff] at hp
  rcases hp with ⟨_, h1⟩ | ⟨_, h1⟩
  · have : n = m := by omega
    subst this
    zify at hfac
    nlinarith
  · omega

/-- 4a + 1 が素数でなければ，f_a(n) が平方数となる n ≠ a なる正の整数 n が存在する。 -/
theorem exists_ne_of_not_prime (a : ℕ) (ha : 0 < a) (hp : ¬ (4 * a + 1).Prime) :
    ∃ n : ℕ, 0 < n ∧ IsSquare (f a n) ∧ n ≠ a := by
  -- 4a + 1 = q p（q は最小素因数，q ≤ p）と分解する。
  set q := (4 * a + 1).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨p, hpq⟩ : q ∣ 4 * a + 1 := Nat.minFac_dvd _
  have hq2 : q ^ 2 ≤ q * p := hpq ▸ Nat.minFac_sq_le_self (by omega) hp
  have hqp : q ≤ p := by nlinarith [hq.two_le]
  -- p, q はともに奇数で，pq ≡ 1 (mod 4) より p ≡ q (mod 4)。
  have hodd : Odd (q * p) := hpq ▸ ⟨2 * a, by ring⟩
  have hqodd : q % 2 = 1 := Nat.odd_iff.1 (Nat.odd_mul.1 hodd).1
  have hpodd : p % 2 = 1 := Nat.odd_iff.1 (Nat.odd_mul.1 hodd).2
  have hmod : p % 4 = q % 4 := by
    have h : (q * p) % 4 = 1 := by omega
    rw [Nat.mul_mod] at h
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hq4 with h1 | h1 <;> rcases hp4 with h2 | h2 <;> rw [h1, h2] at h <;> omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  obtain ⟨n, hn⟩ : ∃ n, n = (p + q - 2) / 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (p - q) / 4 := ⟨_, rfl⟩
  refine ⟨n, by omega, ⟨m, ?_⟩, ?_⟩
  · have e1 : (n : ℤ) * 4 + 2 = p + q := by omega
    have e2 : (m : ℤ) * 4 = p - q := by omega
    have e3 : (4 * a + 1 : ℤ) = q * p := by exact_mod_cast hpq
    unfold f
    have : 16 * ((n : ℤ) ^ 2 + n - a) = 16 * ((m : ℤ) * m) := by
      linear_combination (n * 4 + 2 + p + q : ℤ) * e1 - (m * 4 + p - q : ℤ) * e2 - 4 * e3
    linarith
  · -- 4(a - n) = (p - 1)(q - 1) > 0。
    intro h
    have e1 : n * 4 + 2 = p + q := by omega
    rw [h] at e1
    nlinarith

/-- (2) N_a = 1 と 4a + 1 が素数であることは同値。 -/
theorem part2 (a : ℕ) (ha : 0 < a) : N a = 1 ↔ (4 * a + 1).Prime := by
  have hmem : a ∈ {n : ℕ | 0 < n ∧ IsSquare (f a n)} := ⟨ha, isSquare_f_self a⟩
  unfold N
  constructor
  · intro h
    by_contra hp
    obtain ⟨n, hn, hsq, hne⟩ := exists_ne_of_not_prime a ha hp
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 h
    have h1 : a = x := by rw [hx] at hmem; exact hmem
    have h2 : n = x := by
      have : n ∈ {n : ℕ | 0 < n ∧ IsSquare (f a n)} := ⟨hn, hsq⟩
      rw [hx] at this; exact this
    exact hne (h2.trans h1.symm)
  · intro hp
    rw [Set.ncard_eq_one]
    refine ⟨a, Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun n ⟨hn, hsq⟩ ↦ ?_⟩⟩
    exact eq_of_prime a n hp hn hsq

end TodaiMath.Y2025.Science.Problem04
