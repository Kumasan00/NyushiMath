module

public import Mathlib
import NyushiMath.Lib.Irrational

/-!
# 九州大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Humanities.Problem03

/-- √2 が有理数ならば，互いに素な自然数 p，q（q > 0）を用いて √2 = p / q と書ける。 -/
theorem exists_coprime_of_not_irrational (h : ¬Irrational √2) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧ √2 = p / q := by
  unfold Irrational at h
  push Not at h
  obtain ⟨r, hr⟩ := h
  have hpos : 0 < r := by
    have : (0 : ℝ) < r := by rw [hr]; positivity
    exact_mod_cast this
  refine ⟨r.num.natAbs, r.den, r.den_pos, r.reduced, ?_⟩
  rw [← hr]
  have : ((r.num.natAbs : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast (Rat.num_pos.2 hpos).le)]
  rw [this, ← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]

/-- √2 = p / q（q > 0）ならば，分母を払って2乗すると 2q² = p²。 -/
theorem two_mul_sq_eq_sq {p q : ℕ} (hq : 0 < q) (h : √2 = p / q) : 2 * q ^ 2 = p ^ 2 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have h1 : √2 * q = p := by rw [h]; field_simp
  have h2 : ((2 * q ^ 2 : ℕ) : ℝ) = (p ^ 2 : ℕ) := by
    push_cast
    rw [← h1, mul_pow, Real.sq_sqrt (by norm_num)]
  exact_mod_cast h2

/-- 2q² = p² ならば p は偶数（p が奇数なら p² も奇数）。 -/
theorem even_of_two_mul_sq_eq_sq {p q : ℕ} (h : 2 * q ^ 2 = p ^ 2) : Even p := by
  rcases Nat.even_or_odd p with hp | ⟨k, hk⟩
  · exact hp
  · exfalso
    have h1 : p ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
    omega

/-- (1) √2 は無理数である。 -/
theorem part1 : Irrational √2 := by
  by_contra h
  obtain ⟨p, q, hq, hpq, h⟩ := exists_coprime_of_not_irrational h
  have h1 := two_mul_sq_eq_sq hq h
  obtain ⟨p₁, rfl⟩ := even_of_two_mul_sq_eq_sq h1
  have h2 : 2 * p₁ ^ 2 = q ^ 2 := by linarith
  obtain ⟨q₁, rfl⟩ := even_of_two_mul_sq_eq_sq h2
  have : 2 ∣ Nat.gcd (p₁ + p₁) (q₁ + q₁) :=
    Nat.dvd_gcd ⟨p₁, by ring⟩ ⟨q₁, by ring⟩
  rw [hpq] at this
  omega

/-- x² = 2 のとき，k が偶数なら x^k = 2^(k/2)，k が奇数なら x^k = 2^((k-1)/2) x
（k / 2 は ℕ の切り捨て除算で，k が奇数なら (k - 1) / 2 に等しい）。 -/
theorem pow_eq_of_sq_eq_two {x : ℝ} (hx : x ^ 2 = 2) (k : ℕ) :
    x ^ k = if Even k then (2 : ℝ) ^ (k / 2) else 2 ^ (k / 2) * x := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · simp only [even_two_mul, ↓reduceIte]
    rw [pow_mul, hx, Nat.mul_div_cancel_left j two_pos]
  · simp only [Nat.not_even_iff_odd.2 (odd_two_mul_add_one j), ↓reduceIte]
    rw [pow_succ, pow_mul, hx]
    congr 2
    omega

/-- 二項定理：x² = 2 のとき，(x + 1)ⁿ = a + b x。ここで a は k が偶数の項の和
∑ ₙCₖ 2^(k/2)，b は k が奇数の項の x の係数の和 ∑ ₙCₖ 2^((k-1)/2)（指数はともに k / 2 と書く）。 -/
theorem add_one_pow_eq {x : ℝ} (hx : x ^ 2 = 2) (n : ℕ) :
    (x + 1) ^ n =
      ((∑ k ∈ Finset.range (n + 1), if Even k then n.choose k * 2 ^ (k / 2) else 0 : ℕ) : ℝ) +
      ((∑ k ∈ Finset.range (n + 1), if Even k then 0 else n.choose k * 2 ^ (k / 2) : ℕ) : ℝ) *
        x := by
  rw [add_pow]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_eq_of_sq_eq_two hx k]
  split_ifs <;> ring

/-- n ≥ 1 のとき，b = ∑ ₙCₖ 2^((k-1)/2)（k は奇数）は k = 1 の項 ₙC₁ = n 以上なので 1 以上。 -/
theorem one_le_sum_odd {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ∑ k ∈ Finset.range (n + 1), if Even k then 0 else n.choose k * 2 ^ (k / 2) := by
  have h1 : (if Even 1 then 0 else n.choose 1 * 2 ^ (1 / 2)) = n := by
    simp
  calc 1 ≤ n := hn
    _ = (if Even 1 then 0 else n.choose 1 * 2 ^ (1 / 2)) := h1.symm
    _ ≤ _ := Finset.single_le_sum (f := fun k ↦ if Even k then 0 else n.choose k * 2 ^ (k / 2))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))

/-- 自然数 a，b（n ≥ 1 なら b ≥ 1）を用いて (√2 + 1)ⁿ = a + b√2，(1 - √2)ⁿ = a - b√2 と
表せる（(1 - √2)ⁿ は (√2 + 1)ⁿ の展開で √2 を -√2 に置き換えたもの）。 -/
theorem exists_pow_eq (n : ℕ) :
    ∃ a b : ℕ, (1 ≤ n → 1 ≤ b) ∧ (√2 + 1) ^ n = a + b * √2 ∧ (1 - √2) ^ n = a - b * √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨_, _, one_le_sum_odd, add_one_pow_eq h2 n, ?_⟩
  have h3 : (-√2) ^ 2 = 2 := by rw [neg_sq, h2]
  rw [show 1 - √2 = -√2 + 1 by ring, add_one_pow_eq h3 n]
  ring

/-- √2 - 1 = -(1 - √2) より (√2 - 1)ⁿ = (-1)ⁿ (1 - √2)ⁿ。 -/
theorem sqrt_two_sub_one_pow (n : ℕ) : (√2 - 1) ^ n = (-1) ^ n * (1 - √2) ^ n := by
  rw [← mul_pow]
  ring

/-- n が偶数のとき (√2 + 1)ⁿ + (√2 - 1)ⁿ = 2a。 -/
theorem add_pow_of_even {n : ℕ} (hn : Even n) {a b : ℝ} (h₁ : (√2 + 1) ^ n = a + b * √2)
    (h₂ : (1 - √2) ^ n = a - b * √2) : (√2 + 1) ^ n + (√2 - 1) ^ n = 2 * a := by
  rw [sqrt_two_sub_one_pow, hn.neg_one_pow, h₁, h₂]
  ring

/-- n が奇数のとき (√2 + 1)ⁿ + (√2 - 1)ⁿ = 2b√2。 -/
theorem add_pow_of_odd {n : ℕ} (hn : Odd n) {a b : ℝ} (h₁ : (√2 + 1) ^ n = a + b * √2)
    (h₂ : (1 - √2) ^ n = a - b * √2) : (√2 + 1) ^ n + (√2 - 1) ^ n = 2 * b * √2 := by
  rw [sqrt_two_sub_one_pow, hn.neg_one_pow, h₁, h₂]
  ring

/-- b ≥ 1 のとき 2b√2 は整数でない（整数 m に等しければ -m + 2b√2 = 0 で，√2 が無理数（(1)）
だから 2b = 0 となり矛盾）。 -/
theorem two_mul_mul_sqrt_two_ne_int {b : ℕ} (hb : 1 ≤ b) (m : ℤ) : 2 * (b : ℝ) * √2 ≠ m := by
  intro h
  have h0 := (NyushiMath.eq_zero_of_add_mul_irrational part1 (p := -m) (q := 2 * b)
    (by push_cast; linarith)).2
  have : (1 : ℚ) ≤ b := by exact_mod_cast hb
  linarith

/-- (2) 自然数 n について，(√2 + 1)ⁿ + (√2 - 1)ⁿ が整数となるための必要十分条件は n が偶数である
こと。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℤ, (√2 + 1) ^ n + (√2 - 1) ^ n = m) ↔ Even n := by
  obtain ⟨a, b, hb, h₁, h₂⟩ := exists_pow_eq n
  constructor
  · rintro ⟨m, hm⟩
    by_contra hne
    rw [add_pow_of_odd (Nat.not_even_iff_odd.1 hne) h₁ h₂] at hm
    exact two_mul_mul_sqrt_two_ne_int (hb hn) m hm
  · intro he
    refine ⟨2 * a, ?_⟩
    rw [add_pow_of_even he h₁ h₂]
    push_cast
    ring

namespace Alt.Multiplicity

/-- 2q² = p²（q > 0）とはならない：素因数 2 の個数が左辺は奇数，右辺は偶数。 -/
theorem two_mul_sq_ne_sq {p q : ℕ} (hq : 0 < q) : 2 * q ^ 2 ≠ p ^ 2 := by
  intro h
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := congrArg (multiplicity 2) h
  rw [Nat.multiplicity_mul (by norm_num) (by positivity), Nat.multiplicity_pow,
    Nat.multiplicity_pow, Nat.Prime.multiplicity_self] at h1
  omega

/-- (1) 別解（素因数の個数）：√2 は無理数である。 -/
theorem part1 : Irrational √2 := by
  by_contra h
  obtain ⟨p, q, hq, -, h⟩ := exists_coprime_of_not_irrational h
  exact two_mul_sq_ne_sq hq (two_mul_sq_eq_sq hq h)

end Alt.Multiplicity

namespace Alt.Induction

/-- n ≥ 1 のとき，自然数 x，y（y ≥ 1）を用いて (√2 + 1)ⁿ = x + y√2 と表せ，x² - 2y² = (-1)ⁿ
（数学的帰納法。x_{n+1} = xₙ + 2yₙ，y_{n+1} = xₙ + yₙ で，x_{n+1}² - 2y_{n+1}² = -(xₙ² - 2yₙ²)）。 -/
theorem exists_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : ℕ, 1 ≤ y ∧ (√2 + 1) ^ n = x + y * √2 ∧ (x : ℝ) ^ 2 - 2 * y ^ 2 = (-1) ^ n := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, 1, le_rfl, by push_cast; ring, by push_cast; ring⟩
  | succ k _ ih =>
    obtain ⟨x, y, hy, h₁, h₂⟩ := ih
    refine ⟨x + 2 * y, x + y, by omega, ?_, ?_⟩
    · rw [pow_succ, h₁]
      push_cast
      linear_combination (y : ℝ) * h2
    · rw [pow_succ]
      push_cast
      linear_combination (-1 : ℝ) * h₂

/-- (√2 + 1)ⁿ = x + y√2，x² - 2y² = (-1)ⁿ ならば (√2 - 1)ⁿ = (-1)ⁿ (x - y√2)
（どちらも (√2 + 1)ⁿ の逆数）。 -/
theorem sqrt_two_sub_one_pow_eq {n x y : ℕ} (h₁ : (√2 + 1) ^ n = x + y * √2)
    (h₂ : (x : ℝ) ^ 2 - 2 * y ^ 2 = (-1) ^ n) :
    (√2 - 1) ^ n = (-1) ^ n * (x - y * √2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (√2 + 1) ^ n ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  have hl : (√2 - 1) ^ n * (√2 + 1) ^ n = 1 := by
    rw [← mul_pow]
    rw [show (√2 - 1) * (√2 + 1) = √2 ^ 2 - 1 by ring, h2]
    norm_num
  have hr : (-1) ^ n * (x - y * √2) * (√2 + 1) ^ n = 1 := by
    rw [h₁]
    calc (-1) ^ n * (x - y * √2) * (x + y * √2) = (-1) ^ n * ((x : ℝ) ^ 2 - y ^ 2 * √2 ^ 2) := by
          ring
      _ = 1 := by rw [h2, show (x : ℝ) ^ 2 - y ^ 2 * 2 = (-1) ^ n by linarith, ← mul_pow]; norm_num
  rw [hl, hr]

/-- (2) 別解（数学的帰納法）：自然数 n について，(√2 + 1)ⁿ + (√2 - 1)ⁿ が整数となるための必要十分
条件は n が偶数であること。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℤ, (√2 + 1) ^ n + (√2 - 1) ^ n = m) ↔ Even n := by
  obtain ⟨x, y, hy, h₁, h₂⟩ := exists_pow_eq hn
  have h₃ := sqrt_two_sub_one_pow_eq h₁ h₂
  constructor
  · rintro ⟨m, hm⟩
    by_contra hne
    rw [h₁, h₃, (Nat.not_even_iff_odd.1 hne).neg_one_pow] at hm
    apply two_mul_mul_sqrt_two_ne_int hy m
    rw [← hm]
    ring
  · intro he
    refine ⟨2 * x, ?_⟩
    rw [h₁, h₃, he.neg_one_pow]
    push_cast
    ring

end Alt.Induction

namespace Alt.Recurrence

/-- α = √2 + 1，β = √2 - 1 に対し xₙ = αⁿ + βⁿ は x_{n+2} = 2√2 x_{n+1} - xₙ をみたす
（α + β = 2√2，αβ = 1）。 -/
theorem add_pow_succ_succ (n : ℕ) :
    (√2 + 1) ^ (n + 2) + (√2 - 1) ^ (n + 2) =
      2 * √2 * ((√2 + 1) ^ (n + 1) + (√2 - 1) ^ (n + 1)) - ((√2 + 1) ^ n + (√2 - 1) ^ n) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : 2 * √2 * ((√2 + 1) ^ (n + 1) + (√2 - 1) ^ (n + 1)) - ((√2 + 1) ^ n + (√2 - 1) ^ n) =
      (√2 + 1) ^ n * (2 * √2 * (√2 + 1) - 1) + (√2 - 1) ^ n * (2 * √2 * (√2 - 1) - 1) := by
    ring
  rw [this, pow_add, pow_add]
  congr 2 <;> linear_combination (-1 : ℝ) * h2

/-- すべての自然数 m に対し，整数 A，B を用いて x_{2m+1} = A√2，x_{2m+2} = B と表せる
（数学的帰納法）。 -/
theorem exists_odd_even (m : ℕ) :
    ∃ A B : ℤ, (√2 + 1) ^ (2 * m + 1) + (√2 - 1) ^ (2 * m + 1) = A * √2 ∧
      (√2 + 1) ^ (2 * m + 2) + (√2 - 1) ^ (2 * m + 2) = B := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction m with
  | zero =>
    refine ⟨2, 6, ?_, ?_⟩
    · push_cast
      ring
    · push_cast
      linear_combination (2 : ℝ) * h2
  | succ k ih =>
    obtain ⟨A, B, hA, hB⟩ := ih
    have hodd : (√2 + 1) ^ (2 * (k + 1) + 1) + (√2 - 1) ^ (2 * (k + 1) + 1) =
        ((2 * B - A : ℤ) : ℝ) * √2 := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, add_pow_succ_succ, hA, hB]
      push_cast
      ring
    refine ⟨2 * B - A, 7 * B - 4 * A, hodd, ?_⟩
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring, add_pow_succ_succ,
      show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, hodd, hB]
    push_cast
    linear_combination (2 * (2 * (B : ℝ) - A)) * h2

/-- αⁿ + βⁿ > 0（α > 0，β > 0）。 -/
theorem add_pow_pos (n : ℕ) : 0 < (√2 + 1) ^ n + (√2 - 1) ^ n := by
  have h1 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have : 0 < √2 - 1 := by linarith
  positivity

/-- (2) 別解（漸化式）：自然数 n について，(√2 + 1)ⁿ + (√2 - 1)ⁿ が整数となるための必要十分条件は
n が偶数であること。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℤ, (√2 + 1) ^ n + (√2 - 1) ^ n = m) ↔ Even n := by
  constructor
  · rintro ⟨m, hm⟩
    by_contra hne
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 hne
    obtain ⟨A, B, hA, -⟩ := exists_odd_even k
    have hA0 : (A : ℝ) ≠ 0 := by
      intro h0
      have := add_pow_pos (2 * k + 1)
      rw [hA, h0, zero_mul] at this
      exact lt_irrefl 0 this
    apply Problem03.part1
    refine ⟨(m : ℚ) / A, ?_⟩
    push_cast
    rw [← hm, hA]
    field_simp
  · rintro ⟨k, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨A, B, -, hB⟩ := exists_odd_even j
    exact ⟨B, by rw [show j + 1 + (j + 1) = 2 * j + 2 by ring, hB]⟩

end Alt.Recurrence

end NyushiMath.Kyushu.Y2026.Humanities.Problem03
