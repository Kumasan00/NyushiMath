module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem01

/-- t が無理数で，有理数 u, v が u + vt = 0 をみたせば u = v = 0（v ≠ 0 なら t = -u/v が有理数）。 -/
theorem eq_zero_of_add_mul_eq_zero {t : ℝ} (ht : Irrational t) {u v : ℚ}
    (h : (u : ℝ) + v * t = 0) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    exact ⟨by exact_mod_cast (by simpa using h : (u : ℝ) = 0), rfl⟩
  · exact absurd h ((ht.ratCast_mul hv).ratCast_add u).ne_zero

/-- (1) (x - a)² = b²n より，x² - 2ax + a² - b²n = 0。 -/
theorem part1_root (x : ℝ) (a b : ℚ) (n : ℕ) (h : x = a + b * Real.sqrt n) :
    x ^ 2 + ((-2 * a : ℚ) : ℝ) * x + ((a ^ 2 - b ^ 2 * n : ℚ) : ℝ) = 0 := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  rw [h]
  push_cast
  linear_combination (b : ℝ) ^ 2 * hs

/-- (1) x が無理数のとき，x² + px + q = 0 と x² + p'x + q' = 0 をみたす有理数の組について，
(p - p')x + (q - q') = 0 から p = p'，q = q'。 -/
theorem part1_unique {x : ℝ} (hx : Irrational x) {p q p' q' : ℚ}
    (h : x ^ 2 + p * x + q = 0) (h' : x ^ 2 + p' * x + q' = 0) : p = p' ∧ q = q' := by
  have := eq_zero_of_add_mul_eq_zero hx (u := q - q') (v := p - p') (by
    push_cast
    linear_combination h - h')
  exact ⟨sub_eq_zero.1 this.2, sub_eq_zero.1 this.1⟩

/-- (1) 無理数 x = a + b√n について，x² + px + q = 0 をみたす有理数 p, q は
p = -2a, q = a² - b²n のただ一組である。 -/
theorem part1 (x : ℝ) (a b : ℚ) (n : ℕ) (hx : Irrational x) (_hn : 0 < n)
    (h : x = a + b * Real.sqrt n) (p q : ℚ) :
    x ^ 2 + p * x + q = 0 ↔ p = -2 * a ∧ q = a ^ 2 - b ^ 2 * n := by
  constructor
  · intro h₀
    exact part1_unique hx h₀ (part1_root x a b n h)
  · rintro ⟨rfl, rfl⟩
    exact part1_root x a b n h

/-- ∛n の3乗は n。 -/
theorem cbrt_pow_three (n : ℕ) : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = n := by
  rw [one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) (by norm_num)]

/-- (2) (x - a)³ = b³n より，x³ - 3ax² + 3a²x - a³ - b³n = 0。 -/
theorem part2_root (x : ℝ) (a b : ℚ) (n : ℕ) (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    x ^ 3 + ((-3 * a : ℚ) : ℝ) * x ^ 2 + ((3 * a ^ 2 : ℚ) : ℝ) * x +
      ((-a ^ 3 - b ^ 3 * n : ℚ) : ℝ) = 0 := by
  have hc := cbrt_pow_three n
  rw [h]
  push_cast
  linear_combination (b : ℝ) ^ 3 * hc

/-- (2) x = a + b∛n が無理数ならば ∛n は無理数（有理数なら x も有理数）。 -/
theorem irrational_cbrt {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) : Irrational ((n : ℝ) ^ ((1 : ℝ) / 3)) := by
  rintro ⟨c, hc⟩
  exact hx ⟨a + b * c, by rw [h, ← hc]; push_cast; ring⟩

/-- (2) x = a + b∛n が無理数ならば b ≠ 0（b = 0 なら x = a は有理数）。 -/
theorem b_ne_zero {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) : b ≠ 0 := by
  rintro rfl
  exact hx ⟨a, by rw [h]; simp⟩

/-- (2) c = ∛n が無理数のとき，有理数 A, B, C が Ac² + Bc + C = 0 をみたせば A = B = C = 0。 -/
theorem eq_zero_of_cbrt {n : ℕ} {c : ℝ} (hc : c ^ 3 = n) (hirr : Irrational c) {A B C : ℚ}
    (h : A * c ^ 2 + B * c + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  -- c·(Ac² + Bc + C) - B·(Ac² + Bc + C) = 0 から (A²n - BC) - (B² - AC)c = 0
  obtain ⟨h₁, h₂⟩ := eq_zero_of_add_mul_eq_zero hirr (u := A ^ 2 * n - B * C)
    (v := -(B ^ 2 - A * C)) (by
      push_cast
      linear_combination ((A : ℝ) * c - B) * h - (A : ℝ) ^ 2 * hc)
  rw [neg_eq_zero, sub_eq_zero] at h₂
  rw [sub_eq_zero] at h₁
  -- A ≠ 0 なら (B/A)³ = n より ∛n = B/A が有理数になる
  have hA : A = 0 := by
    by_contra hA
    have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA
    refine hirr ⟨B / A, ?_⟩
    have h₃ : ((B / A : ℚ) : ℝ) ^ 3 = n := by
      have : (B / A) ^ 3 = n := by
        field_simp
        linear_combination B * h₂ - A * h₁
      exact_mod_cast this
    exact (Odd.pow_inj (by decide : Odd 3)).1 (h₃.trans hc.symm)
  subst hA
  have hB : B = 0 := by simpa using h₂
  subst hB
  exact ⟨rfl, rfl, by exact_mod_cast (by simpa using h : (C : ℝ) = 0)⟩

/-- (2) 有理数 P, Q, R が Px² + Qx + R = 0 をみたせば，
Pb²(∛n)² + (2Pa + Q)b∛n + (Pa² + Qa + R) = 0 より P = Q = R = 0。 -/
theorem eq_zero_of_quadratic {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) {P Q R : ℚ}
    (hPQR : P * x ^ 2 + Q * x + R = 0) : P = 0 ∧ Q = 0 ∧ R = 0 := by
  have hb := b_ne_zero hx h
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_cbrt (cbrt_pow_three n) (irrational_cbrt hx h)
    (A := P * b ^ 2) (B := (2 * P * a + Q) * b) (C := P * a ^ 2 + Q * a + R) (by
      rw [h] at hPQR
      push_cast
      linear_combination hPQR)
  have hP : P = 0 := by simpa [hb] using h₁
  subst hP
  have hQ : Q = 0 := by simpa [hb] using h₂
  subst hQ
  exact ⟨rfl, rfl, by simpa using h₃⟩

/-- (2) x が無理数のとき，x³ + px² + qx + r = 0 と x³ + p'x² + q'x + r' = 0 をみたす有理数の組は，
(p - p')x² + (q - q')x + (r - r') = 0 から一致する。 -/
theorem part2_unique {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) {p q r p' q' r' : ℚ}
    (h₀ : x ^ 3 + p * x ^ 2 + q * x + r = 0) (h₀' : x ^ 3 + p' * x ^ 2 + q' * x + r' = 0) :
    p = p' ∧ q = q' ∧ r = r' := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_quadratic hx h (P := p - p') (Q := q - q') (R := r - r') (by
    push_cast
    linear_combination h₀ - h₀')
  exact ⟨sub_eq_zero.1 h₁, sub_eq_zero.1 h₂, sub_eq_zero.1 h₃⟩

/-- (2) 無理数 x = a + b∛n について，x³ + px² + qx + r = 0 をみたす有理数 p, q, r は
p = -3a, q = 3a², r = -a³ - b³n のただ一組である。 -/
theorem part2 (x : ℝ) (a b : ℚ) (n : ℕ) (hx : Irrational x) (_hn : 0 < n)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) (p q r : ℚ) :
    x ^ 3 + p * x ^ 2 + q * x + r = 0 ↔
      p = -3 * a ∧ q = 3 * a ^ 2 ∧ r = -a ^ 3 - b ^ 3 * n := by
  constructor
  · intro h₀
    exact part2_unique hx h h₀ (part2_root x a b n h)
  · rintro ⟨rfl, rfl, rfl⟩
    exact part2_root x a b n h

namespace Alt.Minpoly

open Polynomial

/-- X² - 2aX + (a² - b²n) は有理数の根をもたない
（根 r があれば (r - a)² = (b√n)² より r - a = ±b√n で，x = r または x = 2a - r が有理数になる）。 -/
theorem part1_not_isRoot {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * Real.sqrt n) (r : ℚ) :
    ¬(X ^ 2 + C (-2 * a) * X + C (a ^ 2 - b ^ 2 * n) : ℚ[X]).IsRoot r := by
  intro hr
  have hr' : ((r ^ 2 + -2 * a * r + (a ^ 2 - b ^ 2 * n) : ℚ) : ℝ) = 0 := by
    exact_mod_cast (by simpa using hr : r ^ 2 + -2 * a * r + (a ^ 2 - b ^ 2 * n) = 0)
  push_cast at hr'
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hsq : ((r : ℝ) - a) ^ 2 = (b * Real.sqrt n) ^ 2 := by
    linear_combination hr' - (b : ℝ) ^ 2 * hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h₁ | h₁
  · exact hx ⟨r, by rw [h]; linarith⟩
  · exact hx ⟨2 * a - r, by rw [h]; push_cast; linarith⟩

/-- X² - 2aX + (a² - b²n) は2次で有理数の根をもたないので，ℚ[X] で既約。 -/
theorem part1_irreducible {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * Real.sqrt n) :
    Irreducible (X ^ 2 + C (-2 * a) * X + C (a ^ 2 - b ^ 2 * n) : ℚ[X]) :=
  irreducible_of_degree_le_three_of_not_isRoot
    (by rw [show natDegree (X ^ 2 + C (-2 * a) * X + C (a ^ 2 - b ^ 2 * n) : ℚ[X]) = 2 by
      compute_degree!]; decide)
    (part1_not_isRoot hx h)

/-- 既約でモニックで x を根にもつので，
X² - 2aX + (a² - b²n) は x の ℚ 上の最小多項式。 -/
theorem part1_minpoly {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * Real.sqrt n) :
    minpoly ℚ x = X ^ 2 + C (-2 * a) * X + C (a ^ 2 - b ^ 2 * n) :=
  (minpoly.eq_of_irreducible_of_monic (part1_irreducible hx h)
    (by simpa using part1_root x a b n h) (by monicity!)).symm

/-- x² + px + q = 0 なら，X² + pX + q はモニックで x を根にもち，
次数が最小多項式と同じ 2 なので最小多項式に等しい。 -/
theorem part1_eq_minpoly {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * Real.sqrt n) {p q : ℚ} (h₀ : x ^ 2 + p * x + q = 0) :
    (X ^ 2 + C p * X + C q : ℚ[X]) = minpoly ℚ x :=
  minpoly.unique_of_degree_le_degree_minpoly _ _ (by monicity!) (by simpa using h₀) (by
    rw [part1_minpoly hx h, show degree (X ^ 2 + C (-2 * a) * X + C (a ^ 2 - b ^ 2 * n) : ℚ[X]) = 2
      by compute_degree!]
    compute_degree)

/-- (1) 別解（最小多項式）：無理数 x = a + b√n について，x² + px + q = 0 をみたす有理数 p, q は
p = -2a, q = a² - b²n のただ一組である。 -/
theorem part1 (x : ℝ) (a b : ℚ) (n : ℕ) (hx : Irrational x) (_hn : 0 < n)
    (h : x = a + b * Real.sqrt n) (p q : ℚ) :
    x ^ 2 + p * x + q = 0 ↔ p = -2 * a ∧ q = a ^ 2 - b ^ 2 * n := by
  constructor
  · intro h₀
    -- X² + pX + q と X² - 2aX + (a² - b²n) はともに最小多項式に等しいので係数が一致する
    have he := (part1_eq_minpoly hx h h₀).trans (part1_minpoly hx h)
    have h1 := congrArg (fun f : ℚ[X] => f.coeff 1) he
    have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) he
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h1 h0
    norm_num at h1 h0
    exact ⟨by rw [h1]; ring, h0⟩
  · rintro ⟨rfl, rfl⟩
    exact part1_root x a b n h

/-- X³ - 3aX² + 3a²X - (a³ + b³n) は有理数の根をもたない
（根 r があれば (r - a)³ = (b∛n)³ より r - a = b∛n で，x = r が有理数になる）。 -/
theorem part2_not_isRoot {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) (r : ℚ) :
    ¬(X ^ 3 + C (-3 * a) * X ^ 2 + C (3 * a ^ 2) * X + C (-a ^ 3 - b ^ 3 * n) : ℚ[X]).IsRoot r := by
  intro hr
  have hr' : ((r ^ 3 + -3 * a * r ^ 2 + 3 * a ^ 2 * r + (-a ^ 3 - b ^ 3 * n) : ℚ) : ℝ) = 0 := by
    exact_mod_cast
      (by simpa using hr : r ^ 3 + -3 * a * r ^ 2 + 3 * a ^ 2 * r + (-a ^ 3 - b ^ 3 * n) = 0)
  push_cast at hr'
  have hc := cbrt_pow_three n
  have hcube : ((r : ℝ) - a) ^ 3 = (b * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    linear_combination hr' - (b : ℝ) ^ 3 * hc
  have h₁ := (Odd.pow_inj (by decide : Odd 3)).1 hcube
  exact hx ⟨r, by rw [h]; linarith⟩

/-- X³ - 3aX² + 3a²X - (a³ + b³n) は3次で有理数の根をもたないので，
ℚ[X] で既約。 -/
theorem part2_irreducible {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    Irreducible (X ^ 3 + C (-3 * a) * X ^ 2 + C (3 * a ^ 2) * X + C (-a ^ 3 - b ^ 3 * n) : ℚ[X]) :=
  irreducible_of_degree_le_three_of_not_isRoot
    (by rw [show natDegree (X ^ 3 + C (-3 * a) * X ^ 2 + C (3 * a ^ 2) * X +
      C (-a ^ 3 - b ^ 3 * n) : ℚ[X]) = 3 by compute_degree!]; decide)
    (part2_not_isRoot hx h)

/-- 既約でモニックで x を根にもつので，
X³ - 3aX² + 3a²X - (a³ + b³n) は x の ℚ 上の最小多項式。 -/
theorem part2_minpoly {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    minpoly ℚ x = X ^ 3 + C (-3 * a) * X ^ 2 + C (3 * a ^ 2) * X + C (-a ^ 3 - b ^ 3 * n) :=
  (minpoly.eq_of_irreducible_of_monic (part2_irreducible hx h)
    (by simpa using part2_root x a b n h) (by monicity!)).symm

/-- x³ + px² + qx + r = 0 なら，X³ + pX² + qX + r はモニックで x を根にもち，
次数が最小多項式と同じ 3 なので最小多項式に等しい。 -/
theorem part2_eq_minpoly {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) {p q r : ℚ}
    (h₀ : x ^ 3 + p * x ^ 2 + q * x + r = 0) :
    (X ^ 3 + C p * X ^ 2 + C q * X + C r : ℚ[X]) = minpoly ℚ x :=
  minpoly.unique_of_degree_le_degree_minpoly _ _ (by monicity!) (by simpa using h₀) (by
    rw [part2_minpoly hx h, show degree (X ^ 3 + C (-3 * a) * X ^ 2 + C (3 * a ^ 2) * X +
      C (-a ^ 3 - b ^ 3 * n) : ℚ[X]) = 3 by compute_degree!]
    compute_degree)

/-- (2) 別解（最小多項式）：無理数 x = a + b∛n について，x³ + px² + qx + r = 0 をみたす有理数 p, q, r は
p = -3a, q = 3a², r = -a³ - b³n のただ一組である。 -/
theorem part2 (x : ℝ) (a b : ℚ) (n : ℕ) (hx : Irrational x) (_hn : 0 < n)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) (p q r : ℚ) :
    x ^ 3 + p * x ^ 2 + q * x + r = 0 ↔
      p = -3 * a ∧ q = 3 * a ^ 2 ∧ r = -a ^ 3 - b ^ 3 * n := by
  constructor
  · intro h₀
    -- X³ + pX² + qX + r と X³ - 3aX² + 3a²X - (a³ + b³n) はともに最小多項式に等しいので
    -- 係数が一致する
    have he := (part2_eq_minpoly hx h h₀).trans (part2_minpoly hx h)
    have h2 := congrArg (fun f : ℚ[X] => f.coeff 2) he
    have h1 := congrArg (fun f : ℚ[X] => f.coeff 1) he
    have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) he
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
    norm_num at h2 h1 h0
    exact ⟨by rw [h2]; ring, h1, h0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact part2_root x a b n h

end Alt.Minpoly

namespace Alt.PolynomialDivision

/-- 無理数 x が有理数係数の X² + cX + d の根なら，x を根にもつ有理数係数の X³ + pX² + qX + r は
X² + cX + d で割り切れる（商を X + s，余りを tX + u とすると，X = x を代入して tx + u = 0 より
t = u = 0）。 -/
theorem exists_eq_mul_of_root {x : ℝ} (hx : Irrational x) {c d p q r : ℚ}
    (h₂ : x ^ 2 + c * x + d = 0) (h₃ : x ^ 3 + p * x ^ 2 + q * x + r = 0) :
    ∃ s : ℚ, ∀ y : ℝ, y ^ 3 + p * y ^ 2 + q * y + r = (y ^ 2 + c * y + d) * (y + s) := by
  -- 商は X + (p - c)，余りは (q - d - (p - c)c)X + (r - (p - c)d)
  obtain ⟨hu, ht⟩ := eq_zero_of_add_mul_eq_zero hx (u := r - (p - c) * d)
    (v := q - d - (p - c) * c) (by
      push_cast
      linear_combination h₃ - (x + (p - c)) * h₂)
  have hu' : (r : ℝ) - (p - c) * d = 0 := by exact_mod_cast hu
  have ht' : (q : ℝ) - d - (p - c) * c = 0 := by exact_mod_cast ht
  refine ⟨p - c, fun y => ?_⟩
  push_cast
  linear_combination y * ht' + hu'

/-- x = a + b∛n のとき，X³ - 3aX² + 3a²X - a³ - b³n = 0 すなわち (X - a)³ = b³n の実数解は
x だけである。 -/
theorem eq_of_root {x : ℝ} {a b : ℚ} {n : ℕ} (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) {y : ℝ}
    (hy : y ^ 3 + ((-3 * a : ℚ) : ℝ) * y ^ 2 + ((3 * a ^ 2 : ℚ) : ℝ) * y +
      ((-a ^ 3 - b ^ 3 * n : ℚ) : ℝ) = 0) : y = x := by
  have hcube : (y - a) ^ 3 = (x - a) ^ 3 := by
    have hx₀ := part2_root x a b n h
    push_cast at hy hx₀
    linear_combination hy - hx₀
  exact sub_left_injective ((Odd.pow_inj (by decide : Odd 3)).1 hcube)

/-- 無理数 x = a + b∛n は有理数係数の X² + cX + d の根にならない（根なら，
X³ - 3aX² + 3a²X - a³ - b³n が X² + cX + d で割り切れて有理数の根 -s をもち，-s = x となる）。 -/
theorem quadratic_ne_zero {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) (c d : ℚ) : x ^ 2 + c * x + d ≠ 0 := by
  intro h₂
  obtain ⟨s, hs⟩ := exists_eq_mul_of_root hx h₂ (part2_root x a b n h)
  refine hx ⟨-s, eq_of_root h ?_⟩
  rw [hs]
  push_cast
  ring

/-- x³ + px² + qx + r = 0 と x³ + p'x² + q'x + r' = 0 をみたす有理数の組について p = p'
（p ≠ p' なら，2式の差を p - p' で割って，x は有理数係数の2次式 X² + p''X + q'' の根になる）。 -/
theorem coeff_two_eq {x : ℝ} {a b : ℚ} {n : ℕ} (hx : Irrational x)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) {p q r p' q' r' : ℚ}
    (h₀ : x ^ 3 + p * x ^ 2 + q * x + r = 0) (h₀' : x ^ 3 + p' * x ^ 2 + q' * x + r' = 0) :
    p = p' := by
  by_contra hp
  have hp' : (p : ℝ) - p' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp)
  refine quadratic_ne_zero hx h ((q - q') / (p - p')) ((r - r') / (p - p')) ?_
  push_cast
  field_simp
  linear_combination h₀ - h₀'

/-- (2) 別解（多項式の割り算）：無理数 x = a + b∛n について，x³ + px² + qx + r = 0 をみたす
有理数 p, q, r は p = -3a, q = 3a², r = -a³ - b³n のただ一組である。 -/
theorem part2 (x : ℝ) (a b : ℚ) (n : ℕ) (hx : Irrational x) (_hn : 0 < n)
    (h : x = a + b * (n : ℝ) ^ ((1 : ℝ) / 3)) (p q r : ℚ) :
    x ^ 3 + p * x ^ 2 + q * x + r = 0 ↔
      p = -3 * a ∧ q = 3 * a ^ 2 ∧ r = -a ^ 3 - b ^ 3 * n := by
  constructor
  · intro h₀
    have h₀' := part2_root x a b n h
    have hp := coeff_two_eq hx h h₀ h₀'
    subst hp
    -- p が一致するので，2式の差は x の1次式になり，(1) と同様に q, r も一致する
    obtain ⟨hr, hq⟩ := eq_zero_of_add_mul_eq_zero hx (u := r - (-a ^ 3 - b ^ 3 * n))
      (v := q - 3 * a ^ 2) (by
        push_cast at h₀ h₀' ⊢
        linear_combination h₀ - h₀')
    exact ⟨rfl, sub_eq_zero.1 hq, sub_eq_zero.1 hr⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact part2_root x a b n h

end Alt.PolynomialDivision

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem01
