module

public import Mathlib

/-!
# 東京大学 2025年度入試 理科 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2025/Science/Problem04/README.md)

平方数（0 以上の整数の2乗）であることは `ℤ` 上の `IsSquare` で表す。
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2025.Science.Problem04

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

namespace Alt.Factorization

/-- f_a(n) が平方数であることは，0 以上の整数 k で (2n + 1 + 2k)(2n + 1 - 2k) = 4a + 1 となる
ことと同値（f_a(n) = k² を 4 倍して平方完成し，2乗の差を因数分解する）。 -/
theorem isSquare_f_iff (a n : ℕ) :
    IsSquare (f a n) ↔ ∃ k : ℕ, (2 * n + 1 + 2 * k : ℤ) * (2 * n + 1 - 2 * k) = 4 * a + 1 := by
  unfold f
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.natAbs, ?_⟩
    have hm : (r.natAbs : ℤ) * r.natAbs = r * r := Int.natAbs_mul_self' r
    linear_combination 4 * hr - 4 * hm
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩

/-- (1) 別解（因数分解）：f_a(n) が平方数ならば n ≤ a。 -/
theorem part1 (a n : ℕ) (ha : 0 < a) (hn : 0 < n) (h : IsSquare (f a n)) : n ≤ a := by
  obtain ⟨k, hk⟩ := (isSquare_f_iff a n).1 h
  by_contra! hlt
  -- n = k なら (4n + 1) · 1 = 4a + 1 より n = a となり，n > a に反する。
  have hne : n ≠ k := by
    rintro rfl
    have : (n : ℤ) = a := by linarith
    omega
  -- n < k なら左辺の2因数は正と負で，左辺が負になり 4a + 1 > 0 に反する。
  have hkn : k < n := by
    by_contra! hle
    have h1 : (n : ℤ) < k := by exact_mod_cast lt_of_le_of_ne hle hne
    nlinarith [mul_pos (by positivity : (0 : ℤ) < 2 * n + 1 + 2 * k)
      (by linarith : (0 : ℤ) < 2 * k - (2 * n + 1))]
  -- よって 2n + 1 - 2k ≥ 2 で，4a + 1 ≥ (2n + 1) · 2 = 4n + 2 > 4a + 2 となり矛盾。
  have h2 : (2 : ℤ) ≤ 2 * n + 1 - 2 * k := by omega
  have h3 : (a : ℤ) < n := by exact_mod_cast hlt
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ 2 * n + 1 + 2 * k)]

end Alt.Factorization

namespace Alt.Bijection

/-- N_a は，(2n + 1 + 2k)(2n + 1 - 2k) = 4a + 1 を満たす正の整数 n と 0 以上の整数 k の組 (n, k) の
個数に等しい（f_a(n) が平方数のとき，k は n から1通りに定まる）。 -/
theorem N_eq_ncard_pair (a : ℕ) :
    N a = {p : ℕ × ℕ | 0 < p.1 ∧
      (2 * p.1 + 1 + 2 * p.2 : ℤ) * (2 * p.1 + 1 - 2 * p.2) = 4 * a + 1}.ncard := by
  unfold N
  have : {n : ℕ | 0 < n ∧ IsSquare (f a n)} = Prod.fst '' {p : ℕ × ℕ | 0 < p.1 ∧
      (2 * p.1 + 1 + 2 * p.2 : ℤ) * (2 * p.1 + 1 - 2 * p.2) = 4 * a + 1} := by
    ext n
    simp [Alt.Factorization.isSquare_f_iff]
  rw [this]
  refine Set.InjOn.ncard_image ?_
  rintro ⟨n, k⟩ ⟨_, hk⟩ ⟨n', k'⟩ ⟨_, hk'⟩ (rfl : n = n')
  -- 4k² = (2n + 1)² - (4a + 1) = 4k'² より k = k'。
  have h : (k : ℤ) ^ 2 = (k' : ℤ) ^ 2 := by nlinarith
  have : k = k' := by
    have := (sq_eq_sq₀ (by positivity) (by positivity)).1 h
    exact_mod_cast this
  rw [this]

/-- (n, k) が上の組なら m = 2n + 1 - 2k は正（l = 2n + 1 + 2k > 0 と lm = 4a + 1 > 0 から）。 -/
theorem pos_of_pair (a n k : ℕ)
    (hk : (2 * n + 1 + 2 * k : ℤ) * (2 * n + 1 - 2 * k) = 4 * a + 1) :
    (0 : ℤ) < 2 * n + 1 - 2 * k := by
  by_contra! h
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨(by positivity : (0 : ℤ) ≤ 2 * n + 1 + 2 * k), h⟩)]

/-- lm ≡ 1 (mod 4) なら l ≡ m (mod 4)（l，m を 4 で割った余りを i，j とすると ij ≡ 1 (mod 4) より
(i, j) = (1, 1), (3, 3)）。 -/
theorem mod_four_eq (l m : ℕ) (h : l * m % 4 = 1) : l % 4 = m % 4 := by
  rw [Nat.mul_mod] at h
  have hl : l % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases l % 4 <;> interval_cases m % 4 <;> omega

/-- lm = 4a + 1，l ≥ m を満たす正の整数の組 (l, m) に対し，n = (l + m - 2)/4，k = (l - m)/4 は
正の整数と 0 以上の整数で，l = 2n + 1 + 2k，m = 2n + 1 - 2k を満たす。 -/
theorem exists_pair_of_mul (a l m : ℕ) (ha : 0 < a) (hm : 0 < m) (hml : m ≤ l)
    (hlm : l * m = 4 * a + 1) :
    ∃ n k : ℕ, 0 < n ∧ (2 * n + 1 + 2 * k : ℤ) = l ∧ (2 * n + 1 - 2 * k : ℤ) = m := by
  have hmod := mod_four_eq l m (by omega)
  -- lm は奇数なので l，m も奇数。
  have hodd : Odd (l * m) := hlm ▸ ⟨2 * a, by ring⟩
  have hl2 : l % 2 = 1 := Nat.odd_iff.1 (Nat.odd_mul.1 hodd).1
  have hm2 : m % 2 = 1 := Nat.odd_iff.1 (Nat.odd_mul.1 hodd).2
  obtain ⟨n, hn⟩ : ∃ n, 4 * n + 2 = l + m := ⟨(l + m - 2) / 4, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, 4 * k + m = l := ⟨(l - m) / 4, by omega⟩
  refine ⟨n, k, ?_, by omega, by omega⟩
  -- n = 0 なら l = m = 1 となり 4a + 1 = 1 で a > 0 に反する。
  by_contra! h0
  have hn0 : n = 0 := by omega
  have hl1 : l = 1 := by omega
  have hm1 : m = 1 := by omega
  subst hl1 hm1
  omega

/-- (n, k) ↦ (2n + 1 + 2k, 2n + 1 - 2k) は，上の組 (n, k) 全体から lm = 4a + 1，l ≥ m を満たす
正の整数の組 (l, m) 全体への1対1対応（逆は (l, m) ↦ ((l + m - 2)/4, (l - m)/4)）。
よって N_a はこの組 (l, m) の個数 M_a に等しい。 -/
theorem ncard_pair_eq (a : ℕ) (ha : 0 < a) :
    {p : ℕ × ℕ | 0 < p.1 ∧
      (2 * p.1 + 1 + 2 * p.2 : ℤ) * (2 * p.1 + 1 - 2 * p.2) = 4 * a + 1}.ncard =
    {q : ℕ × ℕ | 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 * q.2 = 4 * a + 1}.ncard := by
  refine Set.ncard_congr (fun p _ ↦ (2 * p.1 + 1 + 2 * p.2, 2 * p.1 + 1 - 2 * p.2)) ?_ ?_ ?_
  · rintro ⟨n, k⟩ ⟨_, hk⟩
    have hpos := pos_of_pair a n k hk
    refine ⟨by omega, by omega, ?_⟩
    have hle : 2 * k ≤ 2 * n + 1 := by omega
    zify [hle]
    linear_combination hk
  · rintro ⟨n, k⟩ ⟨n', k'⟩ ⟨_, hk⟩ ⟨_, hk'⟩ h
    have := pos_of_pair a n k hk
    have := pos_of_pair a n' k' hk'
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨l, m⟩ ⟨hm, hml, hlm⟩
    obtain ⟨n, k, hn, hl', hm'⟩ := exists_pair_of_mul a l m ha hm hml hlm
    refine ⟨(n, k), ⟨hn, ?_⟩, ?_⟩
    · rw [hl', hm']
      exact_mod_cast hlm
    · simp only [Prod.mk.injEq]
      omega

/-- c ≥ 2 のとき，lm = c，l ≥ m を満たす正の整数の組 (l, m) がちょうど1つであることは，c が素数で
あることと同値（つねに (c, 1) があり，c が合成数なら c の最小素因数 q で (c/q, q) もある）。 -/
theorem ncard_mul_eq_one_iff (c : ℕ) (hc : 2 ≤ c) :
    {q : ℕ × ℕ | 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 * q.2 = c}.ncard = 1 ↔ c.Prime := by
  have hmem : (c, 1) ∈ {q : ℕ × ℕ | 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 * q.2 = c} :=
    ⟨by norm_num, by simp; omega, by simp⟩
  rw [Set.ncard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hp
    set q := c.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    obtain ⟨p, hpq⟩ : q ∣ c := Nat.minFac_dvd _
    have hq2 : q ^ 2 ≤ q * p := hpq ▸ Nat.minFac_sq_le_self (by omega) hp
    have hqp : q ≤ p := by nlinarith [hq.two_le]
    have hmem' : (p, q) ∈ {q : ℕ × ℕ | 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 * q.2 = c} :=
      ⟨hq.pos, hqp, by simp only; rw [hpq]; ring⟩
    rw [hx] at hmem hmem'
    have := hmem.trans hmem'.symm
    simp only [Prod.mk.injEq] at this
    have := hq.two_le
    omega
  · intro hp
    refine ⟨(c, 1), Set.eq_singleton_iff_unique_mem.2 ⟨hmem, ?_⟩⟩
    rintro ⟨l, m⟩ ⟨hm, hml, hlm⟩
    simp only at hm hml hlm
    rw [← hlm, Nat.prime_mul_iff] at hp
    rcases hp with ⟨_, h1⟩ | ⟨hmp, h1⟩
    · subst h1; simp [← hlm]
    · have := hmp.two_le
      omega

/-- (2) 別解（1対1対応）：N_a = 1 と 4a + 1 が素数であることは同値。 -/
theorem part2 (a : ℕ) (ha : 0 < a) : N a = 1 ↔ (4 * a + 1).Prime := by
  rw [N_eq_ncard_pair, ncard_pair_eq a ha]
  exact ncard_mul_eq_one_iff _ (by omega)

end Alt.Bijection

end NyushiMath.Tokyo.Y2025.Science.Problem04
