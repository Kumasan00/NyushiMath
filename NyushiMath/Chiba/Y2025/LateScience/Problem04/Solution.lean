module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem04

/-- (3) の f(x) = 2x⁵ - x⁴ - 20x³ + ax² + bx + c（a，b，c は有理数。方程式の解は複素数の範囲で
考える）。 -/
def f (a b c : ℚ) (x : ℂ) : ℂ := 2 * x ^ 5 - x ^ 4 - 20 * x ^ 3 + a * x ^ 2 + b * x + c

/-- 無理数 x と有理数 p，q について，p + qx = 0 ならば p = q = 0（q ≠ 0 なら x = -p/q が有理数になる）。 -/
theorem eq_zero_of_add_mul_irrational {x : ℝ} (hx : Irrational x) {p q : ℚ}
    (h : (p : ℝ) + q * x = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simpa using h
  · refine absurd ?_ (hx.ne_rat (-p / q))
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
    linear_combination h

/-- √3 は無理数である。 -/
theorem irrational_sqrt_three : Irrational √3 := by
  simpa using Nat.prime_three.irrational_sqrt

/-- √6 は無理数である。 -/
theorem irrational_sqrt_six : Irrational √6 := by
  have := (irrational_sqrt_natCast_iff (n := 6)).2 (by
    rintro ⟨r, hr⟩
    have : r ≤ 3 := by nlinarith
    interval_cases r <;> omega)
  simpa using this

/-- √6 = √2 √3。 -/
theorem sqrt_six_eq : √6 = √2 * √3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]

/-- 有理数 p，q，r について，p + q√2 + r√3 = 0 ならば p = q = r = 0（r√3 = -(p + q√2) を
2乗して (1) を使う）。 -/
theorem eq_zero_of_add_sqrt_two_add_sqrt_three {p q r : ℚ}
    (h : (p : ℝ) + q * √2 + r * √3 = 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  -- 2乗すると (p² + 2q² - 3r²) + 2pq√2 = 0
  have hsq : ((p ^ 2 + 2 * q ^ 2 - 3 * r ^ 2 : ℚ) : ℝ) + ((2 * p * q : ℚ) : ℝ) * √2 = 0 := by
    push_cast
    linear_combination (p + q * √2 - r * √3) * h - q ^ 2 * h2 + r ^ 2 * h3
  obtain ⟨-, hpq⟩ := eq_zero_of_add_mul_irrational irrational_sqrt_two hsq
  rcases mul_eq_zero.1 (show p * q = 0 by linarith) with hp | hq
  · -- p = 0 のとき，√2 を掛けて 2q + r√6 = 0
    subst hp
    have h6 : ((2 * q : ℚ) : ℝ) + r * √6 = 0 := by
      push_cast
      rw [sqrt_six_eq]
      linear_combination √2 * h - q * h2
    obtain ⟨hq, hr⟩ := eq_zero_of_add_mul_irrational irrational_sqrt_six h6
    exact ⟨rfl, by linarith, hr⟩
  · -- q = 0 のとき，p + r√3 = 0
    subst hq
    obtain ⟨hp, hr⟩ := eq_zero_of_add_mul_irrational irrational_sqrt_three (by simpa using h)
    exact ⟨hp, rfl, hr⟩

/-- 有理数 c，d について，c² - 2d² = 0 ならば c = d = 0（(c - d√2)(c + d√2) = 0 と (1)）。 -/
theorem eq_zero_of_sq_sub_two_mul_sq {c d : ℚ} (h : c ^ 2 - 2 * d ^ 2 = 0) : c = 0 ∧ d = 0 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h' : ((c : ℝ) - d * √2) * (c + d * √2) = 0 := by
    have : ((c ^ 2 - 2 * d ^ 2 : ℚ) : ℝ) = 0 := by rw [h]; simp
    push_cast at this
    linear_combination this - d ^ 2 * h2
  rcases mul_eq_zero.1 h' with h' | h'
  · exact eq_zero_of_add_mul_irrational irrational_sqrt_two
      (q := -d) (by push_cast; linear_combination h') |>.imp_right neg_eq_zero.1
  · exact eq_zero_of_add_mul_irrational irrational_sqrt_two h'

/-- (1) 有理数 a，b について，a + b√2 = 0 ならば a = b = 0 である。 -/
theorem part1 (a b : ℚ) (h : (a : ℝ) + b * √2 = 0) : a = 0 ∧ b = 0 := by
  exact eq_zero_of_add_mul_irrational irrational_sqrt_two h

/-- (2) 有理数 a，b，c，d について，a + b√2 + c√3 + d√6 = 0 ならば a = b = c = d = 0 である。 -/
theorem part2 (a b c d : ℚ) (h : (a : ℝ) + b * √2 + c * √3 + d * √6 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  -- c - d√2 を掛けると (ac - 2bd) + (bc - ad)√2 + (c² - 2d²)√3 = 0
  have h' : ((a * c - 2 * b * d : ℚ) : ℝ) + ((b * c - a * d : ℚ) : ℝ) * √2 +
      ((c ^ 2 - 2 * d ^ 2 : ℚ) : ℝ) * √3 = 0 := by
    push_cast
    rw [sqrt_six_eq] at h
    linear_combination (c - d * √2) * h + (b * d + d ^ 2 * √3) * h2
  obtain ⟨-, -, hcd⟩ := eq_zero_of_add_sqrt_two_add_sqrt_three h'
  obtain ⟨rfl, rfl⟩ := eq_zero_of_sq_sub_two_mul_sq hcd
  obtain ⟨rfl, rfl⟩ := part1 a b (by simpa using h)
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- (√2 - √3)² = 5 - 2√6。 -/
theorem sq_sqrt_two_sub_sqrt_three : (√2 - √3) ^ 2 = 5 - 2 * √6 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [sqrt_six_eq]
  linear_combination h2 + h3

/-- √2 - √3 は x⁴ - 10x² + 1 = 0 の解である（(√2 - √3)² = 5 - 2√6 を代入）。 -/
theorem quartic_sqrt_two_sub_sqrt_three : (√2 - √3) ^ 4 - 10 * (√2 - √3) ^ 2 + 1 = 0 := by
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  rw [show (√2 - √3) ^ 4 = ((√2 - √3) ^ 2) ^ 2 by ring, sq_sqrt_two_sub_sqrt_three]
  linear_combination 4 * h6

/-- f(x) を x⁴ - 10x² + 1 で割ると，商は 2x - 1，余りは (a - 10)x² + (b - 2)x + c + 1 である。 -/
theorem f_eq (a b c : ℚ) (x : ℂ) :
    f a b c x = (2 * x - 1) * (x ^ 4 - 10 * x ^ 2 + 1) +
      ((a : ℂ) - 10) * x ^ 2 + ((b : ℂ) - 2) * x + ((c : ℂ) + 1) := by
  unfold f
  ring

/-- f(√2 - √3) = (5(a - 10) + c + 1) + (b - 2)√2 + (2 - b)√3 + (20 - 2a)√6（余りに
(√2 - √3)² = 5 - 2√6 を代入）。 -/
theorem f_sqrt_two_sub_sqrt_three (a b c : ℚ) :
    f a b c ((√2 - √3 : ℝ) : ℂ) =
      ((((5 * (a - 10) + c + 1 : ℚ) : ℝ) + ((b - 2 : ℚ) : ℝ) * √2 + ((2 - b : ℚ) : ℝ) * √3 +
        ((20 - 2 * a : ℚ) : ℝ) * √6 : ℝ) : ℂ) := by
  have hq : ((√2 - √3 : ℝ) : ℂ) ^ 4 - 10 * ((√2 - √3 : ℝ) : ℂ) ^ 2 + 1 = 0 := by
    exact_mod_cast quartic_sqrt_two_sub_sqrt_three
  have hs : ((√2 - √3 : ℝ) : ℂ) ^ 2 = ((5 - 2 * √6 : ℝ) : ℂ) := by
    exact_mod_cast sq_sqrt_two_sub_sqrt_three
  rw [f_eq, hq, hs]
  push_cast
  ring

/-- √2 - √3 が f(x) = 0 の解となるのは a = 10，b = 2，c = -1 のときに限る（(2) より）。 -/
theorem f_sqrt_two_sub_sqrt_three_eq_zero_iff (a b c : ℚ) :
    f a b c ((√2 - √3 : ℝ) : ℂ) = 0 ↔ a = 10 ∧ b = 2 ∧ c = -1 := by
  rw [f_sqrt_two_sub_sqrt_three, Complex.ofReal_eq_zero]
  constructor
  · intro h
    obtain ⟨h₁, h₂, -, h₄⟩ := part2 _ _ _ _ h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- x⁴ - 10x² + 1 = (x - (√2 - √3))(x - (√2 + √3))(x - (-√2 - √3))(x - (-√2 + √3))。 -/
theorem quartic_eq (x : ℂ) :
    x ^ 4 - 10 * x ^ 2 + 1 = (x - ((√2 - √3 : ℝ) : ℂ)) * (x - ((√2 + √3 : ℝ) : ℂ)) *
      (x - ((-√2 - √3 : ℝ) : ℂ)) * (x - ((-√2 + √3 : ℝ) : ℂ)) := by
  have hs : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ht : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  push_cast
  linear_combination (2 * x ^ 2 + 1 - ((√2 : ℝ) : ℂ) ^ 2 + ((√3 : ℝ) : ℂ) ^ 2) * hs +
    (2 * x ^ 2 - 1 + ((√2 : ℝ) : ℂ) ^ 2 - ((√3 : ℝ) : ℂ) ^ 2) * ht

/-- a = 10，b = 2，c = -1 のとき f(x) = (2x - 1)(x⁴ - 10x² + 1) で，f(x) = 0 の解は 1/2，
±√2 ± √3 である。 -/
theorem f_eq_zero_iff (z : ℂ) :
    f 10 2 (-1) z = 0 ↔ z = 1 / 2 ∨ z = ((√2 - √3 : ℝ) : ℂ) ∨ z = ((√2 + √3 : ℝ) : ℂ) ∨
      z = ((-√2 - √3 : ℝ) : ℂ) ∨ z = ((-√2 + √3 : ℝ) : ℂ) := by
  have hf : f 10 2 (-1) z = (2 * z - 1) * (z ^ 4 - 10 * z ^ 2 + 1) := by
    rw [f_eq]
    push_cast
    ring
  have hz : 2 * z - 1 = 0 ↔ z = 1 / 2 := by
    constructor
    · intro h
      linear_combination h / 2
    · rintro rfl
      norm_num
  rw [hf, quartic_eq]
  simp only [mul_eq_zero, hz, sub_eq_zero, or_assoc]

/-- 1/2，√2 + √3，-√2 - √3，-√2 + √3 はいずれも √2 - √3 と異なる。 -/
theorem ne_sqrt_two_sub_sqrt_three :
    (1 / 2 : ℂ) ≠ ((√2 - √3 : ℝ) : ℂ) ∧ ((√2 + √3 : ℝ) : ℂ) ≠ ((√2 - √3 : ℝ) : ℂ) ∧
      ((-√2 - √3 : ℝ) : ℂ) ≠ ((√2 - √3 : ℝ) : ℂ) ∧ ((-√2 + √3 : ℝ) : ℂ) ≠ ((√2 - √3 : ℝ) : ℂ) := by
  have h23 : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
  simp only [ne_eq, Complex.ofReal_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- a = 10，b = 2，c = -1 のとき，f(x) = 0 の √2 - √3 と異なる解は 1/2，√2 + √3，-√2 - √3，
-√2 + √3 である。 -/
theorem roots_sdiff :
    {z : ℂ | f 10 2 (-1) z = 0} \ {((√2 - √3 : ℝ) : ℂ)} =
      {(1 / 2 : ℂ), ((√2 + √3 : ℝ) : ℂ), ((-√2 - √3 : ℝ) : ℂ), ((-√2 + √3 : ℝ) : ℂ)} := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ne_sqrt_two_sub_sqrt_three
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff,
    f_eq_zero_iff]
  constructor
  · rintro ⟨h | h | h | h | h, hne⟩
    · exact Or.inl h
    · exact absurd h hne
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, h₁⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), h₂⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), h₃⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), h₄⟩

/-- (3) √2 - √3 が f(x) = 0 の解となるのは a = 10，b = 2，c = -1 のときに限り，そのとき
（前半の答えを代入）√2 - √3 と異なる解は 1/2，√2 + √3，-√2 - √3，-√2 + √3 である。 -/
theorem part3 :
    (∀ a b c : ℚ, f a b c ((√2 - √3 : ℝ) : ℂ) = 0 ↔ a = 10 ∧ b = 2 ∧ c = -1) ∧
      {z : ℂ | f 10 2 (-1) z = 0} \ {((√2 - √3 : ℝ) : ℂ)} =
        {(1 / 2 : ℂ), ((√2 + √3 : ℝ) : ℂ), ((-√2 - √3 : ℝ) : ℂ), ((-√2 + √3 : ℝ) : ℂ)} := by
  exact ⟨f_sqrt_two_sub_sqrt_three_eq_zero_iff, roots_sdiff⟩

namespace Alt.Squaring

/-- 有理数 p，q について，p² = 6q² ならば p = q = 0（(p - q√6)(p + q√6) = 0 と √6 が無理数で
あること）。 -/
theorem eq_zero_of_sq_eq_six_mul_sq {p q : ℚ} (h : p ^ 2 = 6 * q ^ 2) : p = 0 ∧ q = 0 := by
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have h' : ((p : ℝ) - q * √6) * (p + q * √6) = 0 := by
    have : (p : ℝ) ^ 2 = 6 * (q : ℝ) ^ 2 := by exact_mod_cast h
    linear_combination this - q ^ 2 * h6
  rcases mul_eq_zero.1 h' with h' | h'
  · exact eq_zero_of_add_mul_irrational irrational_sqrt_six
      (q := -q) (by push_cast; linear_combination h') |>.imp_right neg_eq_zero.1
  · exact eq_zero_of_add_mul_irrational irrational_sqrt_six h'

/-- a + b√2 = -(c + d√2)√3 の両辺を2乗して (1) を使うと，a² + 2b² = 3c² + 6d²。 -/
theorem sq_add_two_mul_sq_eq {a b c d : ℚ} (h : (a : ℝ) + b * √2 + c * √3 + d * √6 = 0) :
    a ^ 2 + 2 * b ^ 2 = 3 * c ^ 2 + 6 * d ^ 2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [sqrt_six_eq] at h
  have h' : ((a ^ 2 + 2 * b ^ 2 - 3 * c ^ 2 - 6 * d ^ 2 : ℚ) : ℝ) +
      ((2 * a * b - 6 * c * d : ℚ) : ℝ) * √2 = 0 := by
    push_cast
    linear_combination (a + b * √2 - (c + d * √2) * √3) * h + (-b ^ 2 + d ^ 2 * √3 ^ 2) * h2 +
      (c ^ 2 + 2 * c * d * √2 + 2 * d ^ 2) * h3
  linarith [(part1 _ _ h').1]

/-- a + c√3 = -(b + d√3)√2 の両辺を2乗して，√3 について (1) と同様にすると，
a² + 3c² = 2b² + 6d²。 -/
theorem sq_add_three_mul_sq_eq {a b c d : ℚ} (h : (a : ℝ) + b * √2 + c * √3 + d * √6 = 0) :
    a ^ 2 + 3 * c ^ 2 = 2 * b ^ 2 + 6 * d ^ 2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [sqrt_six_eq] at h
  have h' : ((a ^ 2 + 3 * c ^ 2 - 2 * b ^ 2 - 6 * d ^ 2 : ℚ) : ℝ) +
      ((2 * a * c - 4 * b * d : ℚ) : ℝ) * √3 = 0 := by
    push_cast
    linear_combination (a + c * √3 - (b + d * √3) * √2) * h + (-c ^ 2 + d ^ 2 * √2 ^ 2) * h3 +
      (b ^ 2 + 2 * b * d * √3 + 3 * d ^ 2) * h2
  linarith [(eq_zero_of_add_mul_irrational irrational_sqrt_three h').1]

/-- (2) 別解（2通りに分けて2乗）：有理数 a，b，c，d について，a + b√2 + c√3 + d√6 = 0 ならば
a = b = c = d = 0 である。 -/
theorem part2 (a b c d : ℚ) (h : (a : ℝ) + b * √2 + c * √3 + d * √6 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hA := sq_add_two_mul_sq_eq h
  have hB := sq_add_three_mul_sq_eq h
  -- 2式を引くと 4b² = 6c²
  obtain ⟨hb, rfl⟩ := eq_zero_of_sq_eq_six_mul_sq (p := 2 * b) (q := c) (by linarith)
  obtain rfl : b = 0 := by linarith
  -- すると a² = 6d²
  obtain ⟨rfl, rfl⟩ := eq_zero_of_sq_eq_six_mul_sq (p := a) (q := d) (by linarith)
  exact ⟨rfl, rfl, rfl, rfl⟩

end Alt.Squaring

namespace Alt.Substitution

/-- (√2 - √3)³ = 11√2 - 9√3。 -/
theorem cube_sqrt_two_sub_sqrt_three : (√2 - √3) ^ 3 = 11 * √2 - 9 * √3 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linear_combination (√2 - 3 * √3) * h2 + (3 * √2 - √3) * h3

/-- (√2 - √3)⁴ = 49 - 20√6（(√2 - √3)² = 5 - 2√6 の2乗）。 -/
theorem pow_four_sqrt_two_sub_sqrt_three : (√2 - √3) ^ 4 = 49 - 20 * √6 := by
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  rw [show (√2 - √3) ^ 4 = ((√2 - √3) ^ 2) ^ 2 by ring, sq_sqrt_two_sub_sqrt_three]
  linear_combination 4 * h6

/-- (√2 - √3)⁵ = 109√2 - 89√3。 -/
theorem pow_five_sqrt_two_sub_sqrt_three : (√2 - √3) ^ 5 = 109 * √2 - 89 * √3 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [pow_succ, pow_four_sqrt_two_sub_sqrt_three, sqrt_six_eq]
  linear_combination (-20 * √3) * h2 + (20 * √2) * h3

/-- f(√2 - √3) に (√2 - √3)ⁿ（n = 2，…，5）の値を代入して整理すると，
(5a + c - 49) + (b - 2)√2 + (2 - b)√3 + (20 - 2a)√6。 -/
theorem f_sqrt_two_sub_sqrt_three (a b c : ℚ) :
    f a b c ((√2 - √3 : ℝ) : ℂ) =
      ((((5 * a + c - 49 : ℚ) : ℝ) + ((b - 2 : ℚ) : ℝ) * √2 + ((2 - b : ℚ) : ℝ) * √3 +
        ((20 - 2 * a : ℚ) : ℝ) * √6 : ℝ) : ℂ) := by
  have h2 : ((√2 - √3 : ℝ) : ℂ) ^ 2 = ((5 - 2 * √6 : ℝ) : ℂ) := by
    exact_mod_cast sq_sqrt_two_sub_sqrt_three
  have h3 : ((√2 - √3 : ℝ) : ℂ) ^ 3 = ((11 * √2 - 9 * √3 : ℝ) : ℂ) := by
    exact_mod_cast cube_sqrt_two_sub_sqrt_three
  have h4 : ((√2 - √3 : ℝ) : ℂ) ^ 4 = ((49 - 20 * √6 : ℝ) : ℂ) := by
    exact_mod_cast pow_four_sqrt_two_sub_sqrt_three
  have h5 : ((√2 - √3 : ℝ) : ℂ) ^ 5 = ((109 * √2 - 89 * √3 : ℝ) : ℂ) := by
    exact_mod_cast pow_five_sqrt_two_sub_sqrt_three
  unfold f
  rw [h2, h3, h4, h5]
  push_cast
  ring

/-- √2 - √3 が f(x) = 0 の解となるのは a = 10，b = 2，c = -1 のときに限る（(2) より）。 -/
theorem f_sqrt_two_sub_sqrt_three_eq_zero_iff (a b c : ℚ) :
    f a b c ((√2 - √3 : ℝ) : ℂ) = 0 ↔ a = 10 ∧ b = 2 ∧ c = -1 := by
  rw [f_sqrt_two_sub_sqrt_three, Complex.ofReal_eq_zero]
  constructor
  · intro h
    obtain ⟨h₁, h₂, -, h₄⟩ := part2 _ _ _ _ h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- (3) 別解（累乗を直接計算）：√2 - √3 が f(x) = 0 の解となるのは a = 10，b = 2，c = -1 の
ときに限り，そのとき（前半の答えを代入）√2 - √3 と異なる解は 1/2，√2 + √3，-√2 - √3，
-√2 + √3 である。 -/
theorem part3 :
    (∀ a b c : ℚ, f a b c ((√2 - √3 : ℝ) : ℂ) = 0 ↔ a = 10 ∧ b = 2 ∧ c = -1) ∧
      {z : ℂ | f 10 2 (-1) z = 0} \ {((√2 - √3 : ℝ) : ℂ)} =
        {(1 / 2 : ℂ), ((√2 + √3 : ℝ) : ℂ), ((-√2 - √3 : ℝ) : ℂ), ((-√2 + √3 : ℝ) : ℂ)} :=
  ⟨f_sqrt_two_sub_sqrt_three_eq_zero_iff, roots_sdiff⟩

end Alt.Substitution

end NyushiMath.Chiba.Y2025.LateScience.Problem04
