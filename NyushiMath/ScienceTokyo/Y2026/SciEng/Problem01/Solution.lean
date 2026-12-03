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
  have hv : v = 0 := by
    by_contra hv
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    refine ht ⟨-u / v, ?_⟩
    push_cast
    field_simp
    linarith
  subst hv
  exact ⟨by exact_mod_cast (by simpa using h : (u : ℝ) = 0), rfl⟩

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
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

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

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem01
