module

public import Mathlib

/-!
# 平方の差で表される整数（名古屋大学 2025年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Common/DifferenceOfSquares/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Common.DifferenceOfSquares

/-- 条件 (∗)：a ≥ b ≥ 0 かつ a² - b² = c。 -/
def Cond (a b c : ℤ) : Prop := a ≥ b ∧ b ≥ 0 ∧ a ^ 2 - b ^ 2 = c

/-- (∗) から，a - b ≥ 0，a + b ≥ a - b（b ≥ 0 より），(a - b)(a + b) = c（a² - b² の因数分解）。 -/
theorem factor_of_cond {a b c : ℤ} (h : Cond a b c) :
    a - b ≥ 0 ∧ a + b ≥ a - b ∧ (a - b) * (a + b) = c := by
  obtain ⟨hab, hb, hc⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

/-- a² - b² が偶数ならば，a - b と a + b はともに偶数（a + b = (a - b) + 2b で偶奇が一致する）。 -/
theorem even_sub_and_even_add {a b : ℤ} (h : Even ((a - b) * (a + b))) :
    Even (a - b) ∧ Even (a + b) := by
  rcases Int.even_mul.1 h with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨⟨k, hk⟩, ⟨k + b, by linarith⟩⟩
  · exact ⟨⟨k - b, by linarith⟩, ⟨k, hk⟩⟩

/-- x ≥ y ≥ 0，xy = 24 で x，y がともに偶数ならば，(x, y) = (12, 2), (6, 4)
（x = 2s，y = 2t とおくと st = 6，s ≥ t ≥ 0 より t² ≤ 6 で t ≤ 2）。 -/
theorem eq_of_mul_eq_24 {x y : ℤ} (hy : y ≥ 0) (hxy : x ≥ y) (h : x * y = 24)
    (hx2 : Even x) (hy2 : Even y) : (x = 12 ∧ y = 2) ∨ (x = 6 ∧ y = 4) := by
  obtain ⟨s, rfl⟩ := hx2
  obtain ⟨t, rfl⟩ := hy2
  have hst : s * t = 6 := by linarith
  have : t ≤ 2 := by nlinarith
  have : 0 ≤ t := by linarith
  interval_cases t <;> omega

/-- x ≥ y ≥ 0，xy = 25 ならば，(x, y) = (25, 1), (5, 5)（y² ≤ 25 より y ≤ 5）。 -/
theorem eq_of_mul_eq_25 {x y : ℤ} (hy : y ≥ 0) (hxy : x ≥ y) (h : x * y = 25) :
    (x = 25 ∧ y = 1) ∨ (x = 5 ∧ y = 5) := by
  have : y ≤ 5 := by nlinarith
  interval_cases y <;> omega

/-- x，y がともに偶数ならば，xy は 4 の倍数で 26 に等しくない。 -/
theorem not_mul_eq_26 {x y : ℤ} (hx2 : Even x) (hy2 : Even y) : x * y ≠ 26 := by
  have h4 : (4 : ℤ) ∣ x * y :=
    mul_dvd_mul (even_iff_two_dvd.1 hx2) (even_iff_two_dvd.1 hy2)
  intro h
  rw [h] at h4
  omega

/-- (1) 条件 (∗) をみたす (a, b) は，c = 24 のとき (5, 1), (7, 5)，c = 25 のとき (5, 0), (13, 12)，
c = 26 のときなし。 -/
theorem part1 :
    {q : ℤ × ℤ | Cond q.1 q.2 24} = {(5, 1), (7, 5)} ∧
      {q : ℤ × ℤ | Cond q.1 q.2 25} = {(5, 0), (13, 12)} ∧
      {q : ℤ × ℤ | Cond q.1 q.2 26} = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy, hxy, he⟩ := factor_of_cond h
      obtain ⟨hy2, hx2⟩ := even_sub_and_even_add (a := a) (b := b) ⟨12, by linarith⟩
      rcases eq_of_mul_eq_24 hy hxy (by linarith) hx2 hy2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [Cond]
  · ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨hy, hxy, he⟩ := factor_of_cond h
      rcases eq_of_mul_eq_25 hy hxy (by linarith) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [Cond]
  · ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨-, -, he⟩ := factor_of_cond h
    obtain ⟨hy2, hx2⟩ := even_sub_and_even_add (a := a) (b := b) ⟨13, by linarith⟩
    exact not_mul_eq_26 hx2 hy2 (by linarith)

/-- 素数 p について，xy = p^{2n}，x > 0 ならば，ある j ≤ 2n で x = p^j，y = p^{2n-j}。 -/
theorem eq_pow_of_mul_eq_pow {p n : ℕ} (hp : p.Prime) {x y : ℤ} (hx : 0 < x)
    (h : x * y = (p : ℤ) ^ (2 * n)) :
    ∃ j ≤ 2 * n, x = (p : ℤ) ^ j ∧ y = (p : ℤ) ^ (2 * n - j) := by
  obtain ⟨j, hj, hassoc⟩ :=
    (dvd_prime_pow (Nat.prime_iff_prime_int.1 hp) (2 * n)).1 ⟨y, h.symm⟩
  have hxj : x = (p : ℤ) ^ j := Int.eq_of_associated_of_nonneg hassoc hx.le (by positivity)
  refine ⟨j, hj, hxj, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero j (Int.natCast_ne_zero.2 hp.ne_zero))
  rw [← pow_add, Nat.add_sub_cancel' hj, ← h, hxj]

/-- 1 < p のとき，p^j ≤ p^{2n-j} ならば j ≤ n。 -/
theorem le_of_pow_le_pow {p n j : ℕ} (hp : 1 < p) (hj : j ≤ 2 * n)
    (h : (p : ℤ) ^ j ≤ (p : ℤ) ^ (2 * n - j)) : j ≤ n := by
  have := (pow_le_pow_iff_right₀ (by exact_mod_cast hp : (1 : ℤ) < p)).1 h
  omega

/-- (2) c = 4p^{2n} のとき，条件 (∗) をみたす (a, b) は (p^i + p^{2n-i}, p^{2n-i} - p^i)
（i = 0, 1, …, n）。 -/
theorem part2 (p n : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 0 < n) :
    {q : ℤ × ℤ | Cond q.1 q.2 (4 * (p : ℤ) ^ (2 * n))} =
      {q | ∃ i ≤ n,
        q = ((p : ℤ) ^ i + (p : ℤ) ^ (2 * n - i), (p : ℤ) ^ (2 * n - i) - (p : ℤ) ^ i)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hab, hb, hc⟩
    have hprod : (a - b) * (a + b) = 4 * (p : ℤ) ^ (2 * n) := by linarith
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ :=
      even_sub_and_even_add (a := a) (b := b) ⟨2 * (p : ℤ) ^ (2 * n), by linarith⟩
    have hxy : x * y = (p : ℤ) ^ (2 * n) := by
      rw [hx, hy] at hprod
      linarith
    have hpos : 0 < (p : ℤ) ^ (2 * n) := by have := hp.pos; positivity
    have hx0 : 0 < x := by
      rcases lt_trichotomy x 0 with h | h | h
      · linarith
      · rw [h, zero_mul] at hxy
        linarith
      · exact h
    obtain ⟨j, hj, rfl, rfl⟩ := eq_pow_of_mul_eq_pow hp hx0 hxy
    refine ⟨j, le_of_pow_le_pow hp.one_lt hj (by linarith), by linarith, by linarith⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    refine ⟨by linarith [pow_nonneg (Int.natCast_nonneg p) i], ?_, ?_⟩
    · exact sub_nonneg.2 (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega))
    · rw [show (2 * n) = i + (2 * n - i) by omega, pow_add]
      rw [Nat.add_sub_cancel_left]
      ring

namespace Alt.Bound

/-- a - b = d とおくと，(∗) から d ≥ 0，d² ≤ c，a = b + d，d(2b + d) = c が成り立つ
（a² - b² = (a - b)(a + b) で，a - b ≤ a + b）。 -/
theorem exists_sub_of_cond {a b c : ℤ} (h : Cond a b c) :
    ∃ d, 0 ≤ d ∧ d ^ 2 ≤ c ∧ a = b + d ∧ d * (2 * b + d) = c := by
  obtain ⟨hab, hb, hc⟩ := h
  refine ⟨a - b, by linarith, by nlinarith, by ring, by linarith⟩

/-- (1) 別解（a − b の大きさによる絞り込み）：条件 (∗) をみたす (a, b) は，
c = 24 のとき (5, 1), (7, 5)，c = 25 のとき (5, 0), (13, 12)，c = 26 のときなし。 -/
theorem part1 :
    {q : ℤ × ℤ | Cond q.1 q.2 24} = {(5, 1), (7, 5)} ∧
      {q : ℤ × ℤ | Cond q.1 q.2 25} = {(5, 0), (13, 12)} ∧
      {q : ℤ × ℤ | Cond q.1 q.2 26} = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨d, hd0, hd, rfl, he⟩ := exists_sub_of_cond h
      have : d ≤ 4 := by nlinarith
      interval_cases d <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [Cond]
  · ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨d, hd0, hd, rfl, he⟩ := exists_sub_of_cond h
      have : d ≤ 5 := by nlinarith
      interval_cases d <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num [Cond]
  · ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨d, hd0, hd, rfl, he⟩ := exists_sub_of_cond h
    have : d ≤ 5 := by nlinarith
    interval_cases d <;> omega

end Alt.Bound

end NyushiMath.Nagoya.Y2025.Common.DifferenceOfSquares
