module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem04

/-- 条件 (i)：m が 2 以上の整数ならば，n は m³ で割り切れない。 -/
def CondI (n : ℤ) : Prop := ∀ m : ℤ, 2 ≤ m → ¬m ^ 3 ∣ n

/-- 等式 (∗)：y² = x³ + nx かつ x⁴ - 2nx² + n² = 0。 -/
def Star (n : ℤ) (x y : ℚ) : Prop :=
  y ^ 2 = x ^ 3 + n * x ∧ x ^ 4 - 2 * n * x ^ 2 + n ^ 2 = 0

/-- 条件 (ii)：ある有理数の組 (x, y) に対し，(∗) が成り立つ。 -/
def CondII (n : ℤ) : Prop := ∃ x y : ℚ, Star n x y

/-- (1) 有理数 r について，r² が整数ならば r も整数である。 -/
theorem part1 (r : ℚ) (h : ∃ k : ℤ, r ^ 2 = k) : ∃ m : ℤ, r = m := by
  obtain ⟨k, hk⟩ := h
  -- 既約分数 r = p/q で r² = p²/q² も既約なので，分母 q² = 1。
  have hden : r.den ^ 2 = 1 := by rw [← Rat.den_pow, hk, Rat.den_intCast]
  have h1 : r.den = 1 := by simpa using hden
  exact ⟨r.num, (Rat.intCast_num_of_den_eq_one h1).symm⟩

/-- (∗) の第2式は (x² - n)² = 0 なので，n = x²。 -/
theorem sq_eq_of_star {n : ℤ} {x y : ℚ} (h : Star n x y) : x ^ 2 = n := by
  have : (x ^ 2 - n) ^ 2 = 0 := by rw [← h.2]; ring
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- 条件 (i) を満たす n は 0 でない（0 は 2³ で割り切れる）。 -/
theorem ne_zero_of_condI {n : ℤ} (h : CondI n) : n ≠ 0 := by
  rintro rfl
  exact h 2 le_rfl (dvd_zero _)

/-- n = x² のとき，(∗) の第1式は y² = 2x³。 -/
theorem sq_eq_two_mul_cube {n : ℤ} {x y : ℚ} (h : Star n x y) (hn : x ^ 2 = n) :
    y ^ 2 = 2 * x ^ 3 := by
  rw [h.1, ← hn]
  ring

/-- y² = 2x³，x ≠ 0 ならば x > 0。 -/
theorem pos_of_sq_eq_two_mul_cube {x y : ℤ} (hx : x ≠ 0) (h : y ^ 2 = 2 * x ^ 3) : 0 < x := by
  rcases hx.lt_or_gt with hx | hx
  · nlinarith [sq_nonneg y, pow_pos (neg_pos.2 hx) 3]
  · exact hx

/-- x² が 2 以上の整数の3乗で割り切れないとき，どの素数 p についても x は p² で割り切れない
（x の素因数 p の指数は 1 以下）。 -/
theorem not_sq_dvd {x p : ℕ} (h : CondI ((x : ℤ) ^ 2)) (hp : p.Prime) : ¬p ^ 2 ∣ x := by
  rintro ⟨c, rfl⟩
  refine h p (by exact_mod_cast hp.two_le) ⟨p * c ^ 2, ?_⟩
  push_cast
  ring

/-- y² = 2x³（x ≠ 0）で x の素因数の指数が 1 以下ならば，x は奇素数で割り切れない
（割り切れれば 2x³ のその素数の指数が 3 となり，平方数 y² の指数が偶数であることに反する）。 -/
theorem not_dvd_of_ne_two {x y p : ℕ} (hx : x ≠ 0) (h : y ^ 2 = 2 * x ^ 3) (hp : p.Prime)
    (hp2 : p ≠ 2) (hsq : ¬p ^ 2 ∣ x) : ¬p ∣ x := by
  intro hpx
  have := Fact.mk hp
  have h1 : 1 ≤ multiplicity p x := by
    rcases (multiplicity_dvd_iff 1 x).1 (by simpa using hpx) with h | h
    · exact absurd h hx
    · exact h
  have h2 : multiplicity p x < 2 := by
    by_contra h'
    exact hsq ((multiplicity_dvd_iff 2 x).2 (Or.inr (not_lt.1 h')))
  have h0 : multiplicity p 2 = 0 :=
    multiplicity_eq_zero_of_not_dvd fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  have := congrArg (multiplicity p) h
  rw [Nat.multiplicity_pow, Nat.multiplicity_mul two_ne_zero (pow_ne_zero 3 hx),
    Nat.multiplicity_pow, h0] at this
  omega

/-- 0 でない自然数 x が奇素数で割り切れず，4 でも割り切れなければ，x = 1 または x = 2。 -/
theorem eq_one_or_two {x : ℕ} (hx : x ≠ 0) (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ x)
    (h4 : ¬2 ^ 2 ∣ x) : x = 1 ∨ x = 2 := by
  have hx2 := Nat.eq_prime_pow_of_unique_prime_dvd hx fun {d} hd hdx ↦ by
    by_contra h
    exact hodd d hd h hdx
  set k := x.primeFactorsList.length
  have hk : k < 2 := by
    by_contra h
    exact h4 (hx2 ▸ pow_dvd_pow 2 (not_lt.1 h))
  interval_cases k <;> simp_all

/-- (i) と (∗) を満たすならば，x，y は整数で，x > 0，n = x²，y² = 2x³。 -/
theorem int_of_condI_star {n : ℤ} {x y : ℚ} (h1 : CondI n) (h2 : Star n x y) :
    ∃ u a : ℤ, 0 < u ∧ n = u ^ 2 ∧ x = u ∧ y = a ∧ a ^ 2 = 2 * u ^ 3 := by
  have hn := sq_eq_of_star h2
  -- (1) より x は整数。
  obtain ⟨u, rfl⟩ := part1 x ⟨n, hn⟩
  have hy := sq_eq_two_mul_cube h2 hn
  -- (1) より y も整数。
  obtain ⟨a, rfl⟩ := part1 y ⟨2 * u ^ 3, by rw [hy]; push_cast; ring⟩
  have hnu : n = u ^ 2 := by exact_mod_cast hn.symm
  have hya : a ^ 2 = 2 * u ^ 3 := by exact_mod_cast hy
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact ne_zero_of_condI h1 (by rw [hnu]; norm_num)
  exact ⟨u, a, pos_of_sq_eq_two_mul_cube hu0 hya, hnu, rfl, rfl, hya⟩

/-- 正の整数 x が (i)（n = x²）と y² = 2x³ を満たすならば，x = 2。 -/
theorem eq_two_of_condI {x y : ℤ} (hx : 0 < x) (h1 : CondI (x ^ 2)) (h : y ^ 2 = 2 * x ^ 3) :
    x = 2 := by
  lift x to ℕ using hx.le
  have hA : y.natAbs ^ 2 = 2 * x ^ 3 := by
    have := Int.natAbs_sq y
    exact_mod_cast this.trans h
  have hx0 : x ≠ 0 := by exact_mod_cast hx.ne'
  have hsq : ∀ p : ℕ, p.Prime → ¬p ^ 2 ∣ x := fun p hp ↦ not_sq_dvd h1 hp
  rcases eq_one_or_two hx0 (fun p hp hp2 ↦ not_dvd_of_ne_two hx0 hA hp hp2 (hsq p hp))
      (hsq 2 Nat.prime_two) with rfl | rfl
  · -- x = 1 のとき y² = 2 となる整数 y はない。
    have : y.natAbs ≤ 1 := by nlinarith
    interval_cases hy : y.natAbs <;> simp_all
  · rfl

/-- y² = 2·2³ = 16 を満たす整数 y は ±4。 -/
theorem eq_four_or_neg_four {y : ℤ} (h : y ^ 2 = 2 * 2 ^ 3) : y = 4 ∨ y = -4 := by
  have h16 : (y - 4) * (y + 4) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h16 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- n = 4 は条件 (i) を満たす（2 以上の m について m³ ≥ 8 > 4）。 -/
theorem condI_four : CondI 4 := by
  intro m hm hdvd
  have := Int.le_of_dvd (by norm_num) hdvd
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) hm 3]

/-- n = 4 のとき，(x, y) = (2, ±4) は (∗) を満たす。 -/
theorem star_four {y : ℚ} (hy : y = 4 ∨ y = -4) : Star 4 2 y := by
  rcases hy with rfl | rfl <;> constructor <;> norm_num

/-- (2) (i)，(ii) をともに満たす整数 n は 4 だけで，そのような n に対し (∗) を満たす有理数の組
(x, y) は (2, 4)，(2, -4)。 -/
theorem part2 :
    {n : ℤ | CondI n ∧ CondII n} = {4} ∧
      ∀ n : ℤ, CondI n → CondII n → {p : ℚ × ℚ | Star n p.1 p.2} = {(2, 4), (2, -4)} := by
  -- (i)，(∗) を満たす n，x，y は n = 4，x = 2，y = ±4 に限る。
  have key {n : ℤ} {x y : ℚ} (h1 : CondI n) (h2 : Star n x y) :
      n = 4 ∧ x = 2 ∧ (y = 4 ∨ y = -4) := by
    -- x，y は整数で，x > 0，n = x²，y² = 2x³。
    obtain ⟨u, a, hu, rfl, rfl, rfl, hya⟩ := int_of_condI_star h1 h2
    -- 素因数の指数を調べて x = 2。
    obtain rfl := eq_two_of_condI hu h1 hya
    refine ⟨by norm_num, by norm_num, ?_⟩
    rcases eq_four_or_neg_four hya with rfl | rfl
    · left; norm_num
    · right; norm_num
  refine ⟨?_, fun n h1 ⟨x₀, y₀, h₀⟩ ↦ ?_⟩
  · ext n
    constructor
    · rintro ⟨h1, x, y, h2⟩
      exact (key h1 h2).1
    · -- 逆に n = 4 は (i) を満たし，(x, y) = (2, 4) が (∗) を満たす。
      rintro rfl
      exact ⟨condI_four, 2, 4, star_four (Or.inl rfl)⟩
  · obtain rfl := (key h1 h₀).1
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h2
      obtain ⟨-, hx, hy⟩ := key h1 h2
      rcases hy with hy | hy
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact star_four (Or.inl rfl)
      · exact star_four (Or.inr rfl)

namespace Alt.Divisibility

/-- y² = 2x³ ならば x は y を割り切る（x² が y² = x²·2x を割り切るため）。 -/
theorem dvd_of_sq_eq {x y : ℤ} (h : y ^ 2 = 2 * x ^ 3) : x ∣ y :=
  (Int.pow_dvd_pow_iff two_ne_zero).1 ⟨2 * x, by rw [h]; ring⟩

/-- y² = 2x³，x ≠ 0 ならば，ある整数 w で x = 2w²（y = xz とおくと z² = 2x，z は偶数）。 -/
theorem exists_eq_two_mul_sq {x y : ℤ} (hx : x ≠ 0) (h : y ^ 2 = 2 * x ^ 3) :
    ∃ w : ℤ, x = 2 * w ^ 2 := by
  obtain ⟨z, rfl⟩ := dvd_of_sq_eq h
  have hz : z ^ 2 = 2 * x := by
    have : x ^ 2 * (z ^ 2 - 2 * x) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hx))
  obtain ⟨w, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨x, hz⟩
  exact ⟨w, by linarith⟩

/-- 正の整数 x が (i)（n = x²）と y² = 2x³ を満たすならば，x = 2。 -/
theorem eq_two_of_condI {x y : ℤ} (hx : 0 < x) (h1 : CondI (x ^ 2)) (h : y ^ 2 = 2 * x ^ 3) :
    x = 2 := by
  obtain ⟨w, rfl⟩ := exists_eq_two_mul_sq hx.ne' h
  -- n = 4w⁴ は |w|³ で割り切れるので，|w| ≤ 1。
  have hw : |w| < 2 := by
    by_contra hw
    refine h1 |w| (not_lt.1 hw) ⟨4 * |w|, ?_⟩
    rw [show (2 * w ^ 2) ^ 2 = 4 * |w| ^ 4 by rw [← sq_abs w]; ring]
    ring
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hx
  have : w ^ 2 = 1 := by
    rw [← sq_abs]
    have : 0 < |w| := abs_pos.2 hw0
    have : |w| = 1 := by omega
    rw [this, one_pow]
  rw [this, mul_one]

/-- (2) 別解（約数）：(i)，(ii) をともに満たす整数 n は 4 だけで，そのような n に対し (∗) を満たす
有理数の組 (x, y) は (2, 4)，(2, -4)。 -/
theorem part2 :
    {n : ℤ | CondI n ∧ CondII n} = {4} ∧
      ∀ n : ℤ, CondI n → CondII n → {p : ℚ × ℚ | Star n p.1 p.2} = {(2, 4), (2, -4)} := by
  -- (i)，(∗) を満たす n，x，y は n = 4，x = 2，y = ±4 に限る。
  have key {n : ℤ} {x y : ℚ} (h1 : CondI n) (h2 : Star n x y) :
      n = 4 ∧ x = 2 ∧ (y = 4 ∨ y = -4) := by
    -- x，y は整数で，x > 0，n = x²，y² = 2x³。
    obtain ⟨u, a, hu, rfl, rfl, rfl, hya⟩ := int_of_condI_star h1 h2
    -- x = 2w² と書けることと (i) から x = 2。
    obtain rfl := eq_two_of_condI hu h1 hya
    refine ⟨by norm_num, by norm_num, ?_⟩
    rcases eq_four_or_neg_four hya with rfl | rfl
    · left; norm_num
    · right; norm_num
  refine ⟨?_, fun n h1 ⟨x₀, y₀, h₀⟩ ↦ ?_⟩
  · ext n
    constructor
    · rintro ⟨h1, x, y, h2⟩
      exact (key h1 h2).1
    · -- 逆に n = 4 は (i) を満たし，(x, y) = (2, 4) が (∗) を満たす。
      rintro rfl
      exact ⟨condI_four, 2, 4, star_four (Or.inl rfl)⟩
  · obtain rfl := (key h1 h₀).1
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h2
      obtain ⟨-, hx, hy⟩ := key h1 h2
      rcases hy with hy | hy
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hy⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact star_four (Or.inl rfl)
      · exact star_four (Or.inr rfl)

end Alt.Divisibility

end NyushiMath.Tohoku.Y2026.LateScience.Problem04
