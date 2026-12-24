module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Vieta

/-!
# 慶應義塾大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Medicine/Problem03/README.md)

a = z + 1/z は複素数 `a : ℂ` として定義し，a を実数として扱う (2)～(6) では，これに等しい実数を
`a' : ℝ`（仮定 `(a' : ℂ) = a`）で表す。自然数は 1 以上の整数とする。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Medicine.Problem03

open Real Complex

/-- z = cos(2π/7) + i sin(2π/7)。 -/
noncomputable def z : ℂ := Real.cos (2 / 7 * π) + I * Real.sin (2 / 7 * π)

/-- a = z + 1/z。 -/
noncomputable def a : ℂ := z + 1 / z

/-- ド・モアブルの定理：zᵏ = cos(2kπ/7) + i sin(2kπ/7)。 -/
theorem z_pow (k : ℕ) :
    z ^ k = Real.cos (k * (2 / 7 * π)) + I * Real.sin (k * (2 / 7 * π)) := by
  have h := Complex.cos_add_sin_mul_I_pow k (2 / 7 * π : ℂ)
  rw [z, mul_comm I, mul_comm I]
  push_cast
  exact h

/-- z ≠ 0。 -/
theorem z_ne_zero : z ≠ 0 := by
  intro h
  have h₁ : z ^ 7 = 1 := by
    rw [z_pow, show ((7 : ℕ) : ℝ) * (2 / 7 * π) = 2 * π by push_cast; ring]
    simp
  simp [h] at h₁

/-- 1/zᵏ = cos(2kπ/7) - i sin(2kπ/7)。 -/
theorem one_div_z_pow (k : ℕ) :
    1 / z ^ k = Real.cos (k * (2 / 7 * π)) - I * Real.sin (k * (2 / 7 * π)) := by
  rw [div_eq_iff (pow_ne_zero k z_ne_zero), z_pow]
  have h : (Real.cos (k * (2 / 7 * π)) : ℂ) ^ 2 + (Real.sin (k * (2 / 7 * π)) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k * (2 / 7 * π))
  linear_combination -h + (Real.sin (k * (2 / 7 * π)) : ℂ) ^ 2 * I_sq

/-- zᵏ + 1/zᵏ = 2cos(2kπ/7)。 -/
theorem z_pow_add_one_div (k : ℕ) :
    z ^ k + 1 / z ^ k = ((2 * Real.cos (k * (2 / 7 * π)) : ℝ) : ℂ) := by
  rw [one_div_z_pow, z_pow]
  push_cast
  ring

/-- a = 2cos(2π/7)。 -/
theorem a_eq : a = ((2 * Real.cos (2 / 7 * π) : ℝ) : ℂ) := by
  simpa [a] using z_pow_add_one_div 1

/-- a は実数である（(2)～(6) の仮定 `(a' : ℂ) = a` を満たす実数 a' が存在する）。 -/
theorem exists_ofReal_eq_a : ∃ a' : ℝ, (a' : ℂ) = a :=
  ⟨_, a_eq.symm⟩

/-- zʳ = 1 となるのは，r が 7 の倍数のとき（偏角 2rπ/7 が 2π の整数倍のとき）。 -/
theorem z_pow_eq_one_iff (r : ℕ) : z ^ r = 1 ↔ 7 ∣ r := by
  have h : z = Complex.exp (2 * π * I / (7 : ℕ)) := by
    rw [show (2 * π * I / (7 : ℕ) : ℂ) = ((2 / 7 * π : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, z, mul_comm I]
  rw [h]
  exact (Complex.isPrimitiveRoot_exp 7 (by norm_num)).pow_eq_one_iff_dvd r

/-- u⁷ = 1，u ≠ 1 のとき，u + 1/u は x³ + x² - 2x - 1 = 0 の解
（u⁶ + u⁵ + … + u + 1 = 0 の両辺を u³ で割る）。 -/
theorem cubic_of_pow_seven {u : ℂ} (h₇ : u ^ 7 = 1) (h₁ : u ≠ 1) :
    (u + 1 / u) ^ 3 + (u + 1 / u) ^ 2 - 2 * (u + 1 / u) - 1 = 0 := by
  have h₀ : u ≠ 0 := by
    rintro rfl
    norm_num at h₇
  have hsum : u ^ 6 + u ^ 5 + u ^ 4 + u ^ 3 + u ^ 2 + u + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 h₁)
    linear_combination h₇
  have h : (u + 1 / u) ^ 3 + (u + 1 / u) ^ 2 - 2 * (u + 1 / u) - 1 =
      (u ^ 6 + u ^ 5 + u ^ 4 + u ^ 3 + u ^ 2 + u + 1) / u ^ 3 := by
    field_simp
    ring
  rw [h, hsum, zero_div]

/-- k が 7 の倍数でないとき，2cos(2kπ/7) は x³ + x² - 2x - 1 = 0 の解（`cubic_of_pow_seven` で
u = zᵏ とする）。 -/
theorem cubic_cos {k : ℕ} (hk : ¬ 7 ∣ k) {x : ℝ} (hx : x = 2 * Real.cos (k * (2 / 7 * π))) :
    x ^ 3 + x ^ 2 - 2 * x - 1 = 0 := by
  have h := cubic_of_pow_seven (u := z ^ k)
    (by rw [← pow_mul, z_pow_eq_one_iff]; exact dvd_mul_left 7 k)
    (mt (z_pow_eq_one_iff k).1 hk)
  rw [z_pow_add_one_div, ← hx] at h
  exact_mod_cast h

/-- 2cos(2π/7)，2cos(4π/7)，2cos(6π/7) は x³ + x² - 2x - 1 = 0 の解。 -/
theorem cubic_roots :
    ((2 * Real.cos (2 / 7 * π)) ^ 3 + (2 * Real.cos (2 / 7 * π)) ^ 2
        - 2 * (2 * Real.cos (2 / 7 * π)) - 1 = 0) ∧
      ((2 * Real.cos (4 / 7 * π)) ^ 3 + (2 * Real.cos (4 / 7 * π)) ^ 2
        - 2 * (2 * Real.cos (4 / 7 * π)) - 1 = 0) ∧
      ((2 * Real.cos (6 / 7 * π)) ^ 3 + (2 * Real.cos (6 / 7 * π)) ^ 2
        - 2 * (2 * Real.cos (6 / 7 * π)) - 1 = 0) := by
  refine ⟨cubic_cos (k := 1) (by norm_num) ?_, cubic_cos (k := 2) (by norm_num) ?_,
    cubic_cos (k := 3) (by norm_num) ?_⟩ <;> push_cast <;> ring_nf

/-- 0 ≦ s < t ≦ 1 のとき 2cos(tπ) < 2cos(sπ)（cos は 0 から π まで減少する）。 -/
theorem two_cos_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    2 * Real.cos (t * π) < 2 * Real.cos (s * π) := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hs pi_pos.le)
    (mul_le_of_le_one_left pi_pos.le ht) (mul_lt_mul_of_pos_right hst pi_pos)
  linarith

/-- 0 < s < 1，0 < t < 1 で 2cos(sπ) = 2cos(tπ) なら s = t。 -/
theorem eq_of_two_cos_eq {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht₀ : 0 < t) (ht₁ : t < 1)
    (h : 2 * Real.cos (s * π) = 2 * Real.cos (t * π)) : s = t := by
  rcases lt_trichotomy s t with hst | hst | hst
  · exact absurd h (two_cos_lt hs₀.le hst ht₁.le).ne'
  · exact hst
  · exact absurd h (two_cos_lt ht₀.le hst hs₁.le).ne

/-- x³ + x² - 2x - 1 = 0 の3つの解 2cos(2π/7)，2cos(4π/7)，2cos(6π/7) について，解と係数の関係。 -/
theorem vieta :
    2 * Real.cos (2 / 7 * π) + 2 * Real.cos (4 / 7 * π) + 2 * Real.cos (6 / 7 * π) = -1 ∧
      2 * Real.cos (2 / 7 * π) * (2 * Real.cos (4 / 7 * π)) +
        2 * Real.cos (4 / 7 * π) * (2 * Real.cos (6 / 7 * π)) +
        2 * Real.cos (6 / 7 * π) * (2 * Real.cos (2 / 7 * π)) = -2 ∧
      2 * Real.cos (2 / 7 * π) * (2 * Real.cos (4 / 7 * π)) * (2 * Real.cos (6 / 7 * π)) = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := cubic_roots
  have h₁₂ := two_cos_lt (s := 2 / 7) (t := 4 / 7) (by norm_num) (by norm_num) (by norm_num)
  have h₂₃ := two_cos_lt (s := 4 / 7) (t := 6 / 7) (by norm_num) (by norm_num) (by norm_num)
  have := NyushiMath.vieta_cubic (a := (1 : ℝ)) (b := 1) (c := -2) (d := -1) one_ne_zero
    h₁₂.ne' h₂₃.ne' (h₂₃.trans h₁₂).ne (by linear_combination h₁) (by linear_combination h₂)
    (by linear_combination h₃)
  simpa using this

/-- 有理数 u/v は x³ + x² - 2x - 1 = 0 の解でない：整数 u，v が u³ + u²v - 2uv² - v³ = 0 を満たすなら，
u，v はともに偶数（一方でも奇数なら左辺は奇数）。 -/
theorem even_of_cubic_eq_zero {u v : ℤ} (h : u ^ 3 + u ^ 2 * v - 2 * u * v ^ 2 - v ^ 3 = 0) :
    Even u ∧ Even v := by
  have h' : Even (u ^ 3 + u ^ 2 * v - 2 * u * v ^ 2 - v ^ 3) := h ▸ Even.zero
  rcases Int.even_or_odd u with hu | hu <;> rcases Int.even_or_odd v with hv | hv
  · exact ⟨hu, hv⟩
  all_goals
    simp only [← Int.not_even_iff_odd] at hu hv
    simp [Int.even_sub, Int.even_add, Int.even_mul, Int.even_pow, hu, hv] at h'

/-- x³ + x² - 2x - 1 = 0 は有理数の解をもたない（既約分数 u/v とすると，u，v がともに偶数になる）。 -/
theorem cubic_rat_ne_zero (x : ℚ) : x ^ 3 + x ^ 2 - 2 * x - 1 ≠ 0 := by
  intro h
  have hv : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.den_nz
  have hx : x * x.den = x.num := Rat.mul_den_eq_num x
  have h₁ : x.num ^ 3 + x.num ^ 2 * x.den - 2 * x.num * (x.den : ℤ) ^ 2 - (x.den : ℤ) ^ 3 = 0 := by
    have : (x.num : ℚ) ^ 3 + x.num ^ 2 * x.den - 2 * x.num * (x.den : ℚ) ^ 2 -
        (x.den : ℚ) ^ 3 = 0 := by
      rw [← hx]
      linear_combination (x.den : ℚ) ^ 3 * h
    exact_mod_cast this
  obtain ⟨hu, hv⟩ := even_of_cubic_eq_zero h₁
  have h₂ : 2 ∣ Nat.gcd x.num.natAbs x.den :=
    Nat.dvd_gcd (Int.natCast_dvd.1 hu.two_dvd) (Int.natCast_dvd_natCast.1 hv.two_dvd)
  rw [x.reduced] at h₂
  norm_num at h₂

/-- x³ + x² - 2x - 1 = 0 の実数解 x は無理数なので，整数 B，C が Bx + C = 0 を満たすなら B = C = 0。 -/
theorem coeffs_eq_zero_of_linear {x : ℝ} (hx : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) {B C : ℤ}
    (h : (B : ℝ) * x + C = 0) : B = 0 ∧ C = 0 := by
  have hirr : B = 0 := by
    by_contra hB
    have hB' : (B : ℝ) ≠ 0 := Int.cast_ne_zero.2 hB
    have hxq : x = ((-C / B : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hB']
      linear_combination h
    rw [hxq] at hx
    exact cubic_rat_ne_zero _ (by exact_mod_cast hx)
  subst hirr
  exact ⟨rfl, by simpa using h⟩

/-- x が x³ + x² - 2x - 1 = 0 の実数解で，整数 A，B，C が Ax² + Bx + C = 0 を満たすなら A = B = C = 0。
（A ≠ 0 とする。A²(x³ + x² - 2x - 1) を Ax² + Bx + C で割ると商は Ax + A - B で，余りは x の
1次以下の式だから，x が無理数より余りの係数は 0。よって商が 0 になる有理数 (B - A)/A も
x³ + x² - 2x - 1 = 0 の解になり，矛盾。） -/
theorem coeffs_eq_zero_of_quadratic {x : ℝ} (hx : x ^ 3 + x ^ 2 - 2 * x - 1 = 0) {A B C : ℤ}
    (h : (A : ℝ) * x ^ 2 + B * x + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hA : A = 0 := by
    by_contra hA
    have hA' : (A : ℚ) ≠ 0 := Int.cast_ne_zero.2 hA
    obtain ⟨h₁, h₂⟩ := coeffs_eq_zero_of_linear hx (B := -2 * A ^ 2 - B * (A - B) - A * C)
      (C := -A ^ 2 - C * (A - B)) (by
        push_cast
        linear_combination (A : ℝ) ^ 2 * hx - (A * x + A - B) * h)
    have h₁' : -2 * (A : ℚ) ^ 2 - B * (A - B) - A * C = 0 := by exact_mod_cast h₁
    have h₂' : -(A : ℚ) ^ 2 - C * (A - B) = 0 := by exact_mod_cast h₂
    refine cubic_rat_ne_zero ((B - A) / A) ?_
    have hroot : (A : ℚ) * ((B - A) / A) + A - B = 0 := by
      field_simp
      ring
    refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 hA')
    generalize ((B - A) / A : ℚ) = y at hroot ⊢
    linear_combination (A * y ^ 2 + B * y + C) * hroot + y * h₁' + h₂'
  subst hA
  exact ⟨rfl, coeffs_eq_zero_of_linear hx (by simpa using h)⟩

/-- (お)(か)(き)：a³ + pa² + qa + r = 0 となる整数 p，q，r は 1，-2，-1 だけ（a³ + a² - 2a - 1 = 0 との
差をとると，a の2次以下の式が 0 になる）。 -/
theorem coeffs_iff (p q r : ℤ) :
    a ^ 3 + p * a ^ 2 + q * a + r = 0 ↔ p = 1 ∧ q = -2 ∧ r = -1 := by
  have h₁ := cubic_roots.1
  rw [a_eq]
  generalize 2 * Real.cos (2 / 7 * π) = x at h₁ ⊢
  norm_cast
  constructor
  · intro h
    obtain ⟨hp, hq, hr⟩ := coeffs_eq_zero_of_quadratic h₁ (A := p - 1) (B := q + 2) (C := r + 1)
      (by push_cast; linear_combination h - h₁)
    exact ⟨by lia, by lia, by lia⟩
  · rintro ⟨rfl, rfl, rfl⟩
    push_cast
    linear_combination h₁

/-- (1) の対象：3次方程式 x³ + x² - 2x - 1 = 0（(お)(か)(き) の値を代入）の a 以外の解の全体。 -/
def otherRoots : Set ℂ := {x | x ^ 3 + x ^ 2 - 2 * x - 1 = 0 ∧ x ≠ a}

/-- a 以外の2つの解は 2cos(4π/7)，2cos(6π/7)（x³ + x² - 2x - 1 は3つの解で因数分解できる）。 -/
theorem otherRoots_eq : otherRoots =
    {((2 * Real.cos (4 / 7 * π) : ℝ) : ℂ), ((2 * Real.cos (6 / 7 * π) : ℝ) : ℂ)} := by
  obtain ⟨v₁, v₂, v₃⟩ := vieta
  have h₁₂ := two_cos_lt (s := 2 / 7) (t := 4 / 7) (by norm_num) (by norm_num) (by norm_num)
  have h₂₃ := two_cos_lt (s := 4 / 7) (t := 6 / 7) (by norm_num) (by norm_num) (by norm_num)
  ext x
  simp only [otherRoots, a_eq, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  generalize 2 * Real.cos (2 / 7 * π) = α at *
  generalize 2 * Real.cos (4 / 7 * π) = β at *
  generalize 2 * Real.cos (6 / 7 * π) = δ at *
  have v₁' : (α : ℂ) + β + δ = -1 := by exact_mod_cast v₁
  have v₂' : (α : ℂ) * β + β * δ + δ * α = -2 := by exact_mod_cast v₂
  have v₃' : (α : ℂ) * β * δ = 1 := by exact_mod_cast v₃
  have hf : x ^ 3 + x ^ 2 - 2 * x - 1 = (x - α) * ((x - β) * (x - δ)) := by
    linear_combination x ^ 2 * v₁' - x * v₂' + v₃'
  rw [hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨h, hne⟩
    exact h.resolve_left hne
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rcases h with rfl | rfl
    · exact ofReal_injective.ne h₁₂.ne
    · exact ofReal_injective.ne (h₂₃.trans h₁₂).ne

/-- (く)(け)：0 < s < t < 1 で，a 以外の2つの解が 2cos(sπ)，2cos(tπ) となるのは s = 4/7，t = 6/7。 -/
theorem otherRoots_eq_iff {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) :
    otherRoots = {(2 * Real.cos (s * π) : ℂ), (2 * Real.cos (t * π) : ℂ)} ↔
      s = 4 / 7 ∧ t = 6 / 7 := by
  rw [otherRoots_eq]
  constructor
  · intro h
    have h' : (2 * Real.cos (4 / 7 * π) = 2 * Real.cos (s * π) ∧
        2 * Real.cos (6 / 7 * π) = 2 * Real.cos (t * π)) ∨
        (2 * Real.cos (4 / 7 * π) = 2 * Real.cos (t * π) ∧
        2 * Real.cos (6 / 7 * π) = 2 * Real.cos (s * π)) := by
      rw [Set.pair_eq_pair_iff] at h
      exact_mod_cast h
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨(eq_of_two_cos_eq (by norm_num) (by norm_num) hs (hst.trans ht) h₁).symm,
        (eq_of_two_cos_eq (by norm_num) (by norm_num) (hs.trans hst) ht h₂).symm⟩
    · have h₃ := two_cos_lt hs.le hst ht.le
      have h₄ := two_cos_lt (s := 4 / 7) (t := 6 / 7) (by norm_num) (by norm_num) (by norm_num)
      linarith
  · rintro ⟨rfl, rfl⟩
    push_cast
    rfl

/-- (1) (あ) zʳ = 1 を満たす最小の自然数 r は 7 で，どんな自然数 l に対しても zˡ は 1 の 7 乗根であり，
z - 1 ≠ 0，(z⁷ - 1)/(z - 1) = 0 が成り立つ。
(い) 0 < t < 1 で a = 2cos(tπ) となるのは t = 2/7，
(う) z² + 1/z² = a² - 2，(え) z³ + 1/z³ = a(a² - 3)，
(お)(か)(き) a が整数を係数とする方程式 x³ + px² + qx + r = 0 の解になるのは p = 1，q = -2，r = -1，
(く)(け) 0 < s < t < 1 で，この方程式の a 以外の 2 つの解が 2cos(sπ)，2cos(tπ) となるのは
s = 4/7，t = 6/7。 -/
theorem part1 :
    IsLeast {r : ℕ | 1 ≤ r ∧ z ^ r = 1} 7 ∧
      (∀ l : ℕ, 1 ≤ l → (z ^ l) ^ 7 = 1) ∧
      z - 1 ≠ 0 ∧ (z ^ 7 - 1) / (z - 1) = 0 ∧
      (∀ t : ℝ, 0 < t → t < 1 → (a = 2 * Real.cos (t * π) ↔ t = 2 / 7)) ∧
      z ^ 2 + 1 / z ^ 2 = a ^ 2 - 2 ∧
      z ^ 3 + 1 / z ^ 3 = a * (a ^ 2 - 3) ∧
      (∀ p q r : ℤ, a ^ 3 + p * a ^ 2 + q * a + r = 0 ↔ p = 1 ∧ q = -2 ∧ r = -1) ∧
      ∀ s t : ℝ, 0 < s → s < t → t < 1 →
        (otherRoots = {(2 * Real.cos (s * π) : ℂ), (2 * Real.cos (t * π) : ℂ)} ↔
          s = 4 / 7 ∧ t = 6 / 7) := by
  have h₇ : z ^ 7 = 1 := (z_pow_eq_one_iff 7).2 dvd_rfl
  have hz₁ : z - 1 ≠ 0 := by
    refine sub_ne_zero.2 fun h ↦ ?_
    have := (z_pow_eq_one_iff 1).1 (by rw [h, one_pow])
    norm_num at this
  have hz₀ := z_ne_zero
  refine ⟨⟨⟨by norm_num, h₇⟩, fun r hr ↦ Nat.le_of_dvd hr.1 ((z_pow_eq_one_iff r).1 hr.2)⟩,
    fun l _ ↦ by rw [← pow_mul, mul_comm, pow_mul, h₇, one_pow], hz₁, ?_, fun t ht₀ ht₁ ↦ ?_,
    ?_, ?_, coeffs_iff, fun s t ↦ otherRoots_eq_iff⟩
  · rw [h₇, sub_self, zero_div]
  · rw [a_eq]
    constructor
    · intro h
      exact (eq_of_two_cos_eq (by norm_num) (by norm_num) ht₀ ht₁ (by exact_mod_cast h)).symm
    · rintro rfl
      push_cast
      rfl
  · rw [a]
    field_simp
    ring
  · rw [a]
    field_simp
    ring

/-- a' = 2cos(2π/7)。 -/
theorem a'_eq {a' : ℝ} (ha : (a' : ℂ) = a) : a' = 2 * Real.cos (2 / 7 * π) :=
  ofReal_injective (ha.trans a_eq)

/-- a³ + a² - 2a - 1 = 0。 -/
theorem a'_cubic {a' : ℝ} (ha : (a' : ℂ) = a) : a' ^ 3 + a' ^ 2 - 2 * a' - 1 = 0 :=
  a'_eq ha ▸ cubic_roots.1

/-- 1 < a < √2（π/4 < 2π/7 < π/3 より）。 -/
theorem a'_bounds {a' : ℝ} (ha : (a' : ℂ) = a) : 1 < a' ∧ a' < √2 := by
  have h₁ := two_cos_lt (s := 2 / 7) (t := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := two_cos_lt (s := 1 / 4) (t := 2 / 7) (by norm_num) (by norm_num) (by norm_num)
  rw [one_div_mul_eq_div, Real.cos_pi_div_three] at h₁
  rw [one_div_mul_eq_div, Real.cos_pi_div_four] at h₂
  rw [a'_eq ha]
  constructor <;> linarith

/-- (2) √m < a < √(m + 1) を満たす自然数 m は (こ) 1。 -/
theorem part2 {a' : ℝ} (ha : (a' : ℂ) = a) :
    {m : ℕ | 1 ≤ m ∧ √m < a' ∧ a' < √(m + 1)} = {1} := by
  obtain ⟨h₁, h₂⟩ := a'_bounds ha
  have h₀ : 0 < a' := by linarith
  have h₁' : 1 < a' ^ 2 := by nlinarith
  have h₂' : a' ^ 2 < 2 := (Real.lt_sqrt h₀.le).1 h₂
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Real.sqrt_lt' h₀, Real.lt_sqrt h₀.le]
  constructor
  · rintro ⟨_, h₃, h₄⟩
    have h₅ : m < 2 := by exact_mod_cast h₃.trans h₂'
    have h₆ : 1 < m + 1 := by exact_mod_cast h₁'.trans h₄
    lia
  · rintro rfl
    exact ⟨le_rfl, by rwa [Nat.cast_one], by rw [Nat.cast_one]; linarith⟩

/-- f(x) = x³ + x² - 2x - 1 は x ≧ 1 で増加する。 -/
theorem f_strictMonoOn : StrictMonoOn (fun x : ℝ ↦ x ^ 3 + x ^ 2 - 2 * x - 1) (Set.Ici 1) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have h : 0 < (y - x) * (y ^ 2 + x * y + x ^ 2 + y + x - 2) :=
    mul_pos (sub_pos.2 hxy) (by nlinarith)
  linear_combination h

/-- √1.5 < a < √1.6（f(√1.5) < 0 < f(√1.6) より）。 -/
theorem a'_bounds_tenth {a' : ℝ} (ha : (a' : ℂ) = a) : √(15 / 10) < a' ∧ a' < √(16 / 10) := by
  have h₁ : (1 : ℝ) < √(15 / 10) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₂ : √(16 / 10) < (3 / 2 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h₃ : √(15 / 10) < √(16 / 10 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have e₁ := Real.sq_sqrt (show (0 : ℝ) ≤ 15 / 10 by norm_num)
  have e₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 16 / 10 by norm_num)
  have hmem : a' ∈ Set.Ici (1 : ℝ) := (a'_bounds ha).1.le
  constructor
  · refine (f_strictMonoOn.lt_iff_lt h₁.le hmem).1 ?_
    simp only [a'_cubic ha]
    calc √(15 / 10) ^ 3 + √(15 / 10) ^ 2 - 2 * √(15 / 10) - 1 = (1 - √(15 / 10)) / 2 := by
          linear_combination (√(15 / 10) + 1) * e₁
      _ < 0 := by linarith
  · refine (f_strictMonoOn.lt_iff_lt hmem (h₁.trans h₃).le).1 ?_
    simp only [a'_cubic ha]
    calc (0 : ℝ) < (3 - 2 * √(16 / 10)) / 5 := by linarith
      _ = √(16 / 10) ^ 3 + √(16 / 10) ^ 2 - 2 * √(16 / 10) - 1 := by
          linear_combination -(√(16 / 10) + 1) * e₂

/-- 15/10 < a² < 16/10 のとき，√(n/10) < a < √((n + 1)/10) を満たす自然数 n は 15 だけ。 -/
theorem setOf_eq_fifteen {x : ℝ} (hx : 0 < x) (h₁ : 15 / 10 < x ^ 2) (h₂ : x ^ 2 < 16 / 10) :
    {n : ℕ | 1 ≤ n ∧ √(n / 10) < x ∧ x < √((n + 1) / 10)} = {15} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Real.sqrt_lt' hx, Real.lt_sqrt hx.le]
  constructor
  · rintro ⟨_, h₃, h₄⟩
    have h₅ : (n : ℝ) < 16 := by linarith
    have h₆ : (15 : ℝ) < n + 1 := by linarith
    have h₅' : n < 16 := by exact_mod_cast h₅
    have h₆' : 15 < n + 1 := by exact_mod_cast h₆
    lia
  · rintro rfl
    push_cast
    exact ⟨by norm_num, h₁, by linarith⟩

/-- (3) √(n/10) < a < √((n + 1)/10) を満たす自然数 n は (さ) 15。 -/
theorem part3 {a' : ℝ} (ha : (a' : ℂ) = a) :
    {n : ℕ | 1 ≤ n ∧ √(n / 10) < a' ∧ a' < √((n + 1) / 10)} = {15} := by
  obtain ⟨h₁, h₂⟩ := a'_bounds_tenth ha
  have h₀ : 0 < a' := by linarith [(a'_bounds ha).1]
  exact setOf_eq_fifteen h₀ ((Real.sqrt_lt' h₀).1 h₁) ((Real.lt_sqrt h₀.le).1 h₂)

/-- b = 2cos(4π/7)（(く) の値を代入）。 -/
noncomputable def b : ℝ := 2 * Real.cos (4 / 7 * π)

/-- c = 2cos(6π/7)（(け) の値を代入）。 -/
noncomputable def c : ℝ := 2 * Real.cos (6 / 7 * π)

/-- c < b < 0。 -/
theorem c_lt_b_and_b_neg : c < b ∧ b < 0 := by
  have h := two_cos_lt (s := 1 / 2) (t := 4 / 7) (by norm_num) (by norm_num) (by norm_num)
  rw [one_div_mul_eq_div, Real.cos_pi_div_two, mul_zero] at h
  exact ⟨two_cos_lt (by norm_num) (by norm_num) (by norm_num), h⟩

/-- |b| = -2cos(4π/7) = 2cos(3π/7)。 -/
theorem abs_b : |b| = 2 * Real.cos (3 / 7 * π) := by
  rw [abs_of_neg c_lt_b_and_b_neg.2, b, show 3 / 7 * π = π - 4 / 7 * π by ring, Real.cos_pi_sub]
  ring

/-- |c| = -2cos(6π/7) = 2cos(π/7)。 -/
theorem abs_c : |c| = 2 * Real.cos (1 / 7 * π) := by
  obtain ⟨h₁, h₂⟩ := c_lt_b_and_b_neg
  rw [abs_of_neg (h₁.trans h₂), c, show 1 / 7 * π = π - 6 / 7 * π by ring, Real.cos_pi_sub]
  ring

/-- (4) 大小関係は |b| < a < |c|（(し) |b|，(す) a，(せ) |c|）。 -/
theorem part4 {a' : ℝ} (ha : (a' : ℂ) = a) : |b| < a' ∧ a' < |c| := by
  rw [abs_b, abs_c, a'_eq ha]
  exact ⟨two_cos_lt (by norm_num) (by norm_num) (by norm_num),
    two_cos_lt (by norm_num) (by norm_num) (by norm_num)⟩

/-- (5) の対象：p，q，r を3辺の長さとする三角形が存在する：平面上の同一直線上にない3点 A，B，C で，
BC = p，CA = q，AB = r を満たすものがある。 -/
def ExistsTriangle (p q r : ℝ) : Prop :=
  ∃ A B C : EuclideanSpace ℝ (Fin 2),
    AffineIndependent ℝ ![A, B, C] ∧ dist B C = p ∧ dist C A = q ∧ dist A B = r

/-- 2辺の和が残りの1辺より小さい三角形は存在しない（三角不等式）。 -/
theorem not_existsTriangle_of_add_lt {p q r : ℝ} (h : p + q < r) : ¬ ExistsTriangle p q r := by
  rintro ⟨A, B, C, _, rfl, rfl, rfl⟩
  have := dist_triangle A C B
  rw [dist_comm A C, dist_comm C B] at this
  linarith

/-- -1/2 < b（f(x) = x³ + x² - 2x - 1 = (x - a)(x - b)(x - c) について f(-1/2) = 1/8 > 0 だから，
-1/2 は負の解 c と b の間にある）。 -/
theorem neg_half_lt_b : -1 / 2 < b := by
  obtain ⟨v₁, v₂, v₃⟩ := vieta
  obtain ⟨hcb, -⟩ := c_lt_b_and_b_neg
  have ha := two_cos_lt (s := 2 / 7) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [one_div_mul_eq_div, Real.cos_pi_div_two, mul_zero] at ha
  change _ + b + c = -1 at v₁
  change _ * b + b * c + c * _ = -2 at v₂
  change _ * b * c = 1 at v₃
  generalize 2 * Real.cos (2 / 7 * π) = α at *
  have hf : (-1 / 2 - α) * ((-1 / 2 - b) * (-1 / 2 - c)) = 1 / 8 := by
    linear_combination (-1 / 4) * v₁ - (1 / 2) * v₂ - v₃
  by_contra! h
  have : 0 ≤ (-1 / 2 - b) * (-1 / 2 - c) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- (5) a，|b|，|c| を3辺の長さとする三角形は存在しない。 -/
theorem part5 {a' : ℝ} (ha : (a' : ℂ) = a) : ¬ ExistsTriangle a' |b| |c| := by
  obtain ⟨hcb, hb⟩ := c_lt_b_and_b_neg
  have hsum : a' + b + c = -1 := a'_eq ha ▸ vieta.1
  have hb' := neg_half_lt_b
  apply not_existsTriangle_of_add_lt
  rw [abs_of_neg hb, abs_of_neg (hcb.trans hb)]
  linarith

/-- (6) の γ：原点 O と点 A(z³) を通る直線 OA に関して，点 B(iz) と対称な点を表す複素数。 -/
noncomputable def γ : ℂ := EuclideanGeometry.reflection line[ℝ, (0 : ℂ), z ^ 3] (I * z)

/-- z³ ≠ 0。 -/
theorem z_pow_three_ne_zero : z ^ 3 ≠ 0 := pow_ne_zero 3 z_ne_zero

/-- |z| = 1 より z̄ = 1/z。 -/
theorem conj_z : (starRingEnd ℂ) z = 1 / z := by
  have h := one_div_z_pow 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  rw [h, z, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
  ring

/-- 直線 OA に関する対称移動は，偏角 6π/7 の直線に関する対称移動 v ↦ z⁶v̄ で，γ = -iz⁵。 -/
theorem γ_eq_neg : γ = -(I * z ^ 5) := by
  have hz := z_ne_zero
  rw [γ, NyushiMath.reflection_line_eq z_pow_three_ne_zero.symm]
  simp only [sub_zero, zero_add, map_pow, map_mul, conj_z, conj_I]
  field_simp

/-- a√(4 - a²) = 2sin(4π/7)（√(4 - a²) = 2sin(2π/7) と2倍角の公式）。 -/
theorem a'_mul_sqrt {a' : ℝ} (ha : (a' : ℂ) = a) :
    a' * √(4 - a' ^ 2) = 2 * Real.sin (4 / 7 * π) := by
  have hsin : 0 < Real.sin (2 / 7 * π) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsqrt : √(4 - a' ^ 2) = 2 * Real.sin (2 / 7 * π) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith), a'_eq ha]
    linear_combination 4 * Real.sin_sq_add_cos_sq (2 / 7 * π)
  rw [hsqrt, a'_eq ha, show 4 / 7 * π = 2 * (2 / 7 * π) by ring, Real.sin_two_mul]
  ring

/-- γ = 2sin(4π/7)z³ - iz（γ + iz = i(z - z⁵) = iz³(1/z² - z²)）。 -/
theorem γ_eq : γ = ((2 * Real.sin (4 / 7 * π) : ℝ) : ℂ) * z ^ 3 - I * z := by
  have h₁ := z_pow 2
  have h₂ := one_div_z_pow 2
  rw [show ((2 : ℕ) : ℝ) * (2 / 7 * π) = 4 / 7 * π by push_cast; ring] at h₁ h₂
  have h₃ : z ^ 3 * (1 / z ^ 2) = z := by
    have hz := z_ne_zero
    field_simp
  rw [γ_eq_neg]
  rw [ofReal_mul, ofReal_ofNat]
  linear_combination -I * h₃ + I * z ^ 3 * h₂ - I * z ^ 3 * h₁ -
    2 * z ^ 3 * Real.sin (4 / 7 * π) * I_sq

/-- z³，iz の実数係数の1次結合の表し方は1通り（iz³z̄² = iz だから z² と i の1次結合を比べる。
z² の実部 cos(4π/7) は 0 でない）。 -/
theorem coeffs_eq {s t s' t' : ℝ}
    (h : (s : ℂ) * z ^ 3 + t * (I * z) = s' * z ^ 3 + t' * (I * z)) : s = s' ∧ t = t' := by
  have h₁ : ((s - s' : ℝ) : ℂ) * z ^ 2 + ((t - t' : ℝ) : ℂ) * I = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left z_ne_zero
    push_cast
    linear_combination h
  rw [z_pow, show ((2 : ℕ) : ℝ) * (2 / 7 * π) = 4 / 7 * π by push_cast; ring] at h₁
  have hre := congrArg Complex.re h₁
  have him := congrArg Complex.im h₁
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_re,
    zero_im] at hre him
  have hcos : Real.cos (4 / 7 * π) ≠ 0 := by
    have := c_lt_b_and_b_neg.2
    unfold b at this
    intro h₀
    linarith
  have hs : s - s' = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_right hcos
    linear_combination hre
  rw [hs] at him
  exact ⟨by linarith, by linarith⟩

/-- (6) 実数 s，t を用いて γ = sz³ + tiz と表すと，(そ) s = a√(4 - a²)，(た) t = -1。 -/
theorem part6 {a' : ℝ} (ha : (a' : ℂ) = a) (s t : ℝ) :
    γ = s * z ^ 3 + t * (I * z) ↔ s = a' * √(4 - a' ^ 2) ∧ t = -1 := by
  rw [a'_mul_sqrt ha, γ_eq]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := coeffs_eq (s := 2 * Real.sin (4 / 7 * π)) (t := -1) (s' := s) (t' := t) (by
      rw [← h]
      push_cast
      ring)
    exact ⟨h₁.symm, h₂.symm⟩
  · rintro ⟨rfl, rfl⟩
    push_cast
    ring

/-- (7) の w = (1 + √3 i)/2。 -/
noncomputable def w : ℂ := (1 + √3 * I) / 2

/-- zᵈ = e^{2dπi/7}。 -/
theorem z_pow_eq_exp (d : ℕ) : z ^ d = Complex.exp (((d * (2 / 7 * π) : ℝ) : ℂ) * I) := by
  rw [z_pow, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_comm I]

/-- wᵈ = e^{dπi/3}（w = cos(π/3) + i sin(π/3)）。 -/
theorem w_pow_eq_exp (d : ℕ) : w ^ d = Complex.exp (((d * (π / 3) : ℝ) : ℂ) * I) := by
  have h : w = Complex.exp (((π / 3 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three, w]
    push_cast
    ring
  rw [h, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- |zᵈ| = 1。 -/
theorem norm_z_pow (d : ℕ) : ‖z ^ d‖ = 1 := by
  rw [z_pow_eq_exp, Complex.norm_exp_ofReal_mul_I]

/-- |wᵈ| = 1。 -/
theorem norm_w_pow (d : ℕ) : ‖w ^ d‖ = 1 := by
  rw [w_pow_eq_exp, Complex.norm_exp_ofReal_mul_I]

/-- |zᵈ + wᵈ| ≦ |zᵈ| + |wᵈ| = 2。 -/
theorem norm_le_two (d : ℕ) : ‖z ^ d + w ^ d‖ ≤ 2 := by
  have := norm_add_le (z ^ d) (w ^ d)
  rw [norm_z_pow, norm_w_pow] at this
  linarith

/-- zᵈ = wᵈ となるのは，d が 42 の倍数のとき（dπ/3 - 2dπ/7 = dπ/21 が 2π の整数倍のとき）。 -/
theorem z_pow_eq_w_pow_iff (d : ℕ) : z ^ d = w ^ d ↔ 42 ∣ d := by
  rw [z_pow_eq_exp, w_pow_eq_exp, eq_comm, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    have h₁ : (d * (π / 3) : ℝ) = d * (2 / 7 * π) + n * (2 * π) := by
      have : (((d * (π / 3) : ℝ) : ℂ)) * I =
          ((d * (2 / 7 * π) + n * (2 * π) : ℝ) : ℂ) * I := by
        rw [hn]
        push_cast
        ring
      exact_mod_cast mul_right_cancel₀ I_ne_zero this
    have h₂ : (d : ℝ) = 42 * n := by
      refine mul_right_cancel₀ pi_ne_zero ?_
      linear_combination 21 * h₁
    exact Int.natCast_dvd_natCast.1 ⟨n, by exact_mod_cast h₂⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- |zᵈ + wᵈ| = 2 となるのは，zᵈ = wᵈ のとき，すなわち d が 42 の倍数のとき
（|zᵈ| = |wᵈ| = 1 より |zᵈ + wᵈ|² + |zᵈ - wᵈ|² = 4）。 -/
theorem norm_eq_two_iff (d : ℕ) : ‖z ^ d + w ^ d‖ = 2 ↔ 42 ∣ d := by
  rw [← z_pow_eq_w_pow_iff]
  constructor
  · intro h
    have := parallelogram_law_with_norm ℝ (z ^ d) (w ^ d)
    rw [h, norm_z_pow, norm_w_pow] at this
    have h₀ : ‖z ^ d - w ^ d‖ * ‖z ^ d - w ^ d‖ = 0 := by linarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (mul_self_eq_zero.1 h₀))
  · intro h
    rw [← h, ← two_mul, norm_mul, norm_z_pow]
    norm_num

/-- 1 ≦ d ≦ 2026 の 42 の倍数は 2026 = 42・48 + 10 より 48 個。 -/
theorem ncard_multiples : {d ∈ Set.Icc (1 : ℕ) 2026 | 42 ∣ d}.ncard = 48 := by
  have h : {d ∈ Set.Icc (1 : ℕ) 2026 | 42 ∣ d} =
      (({d ∈ Finset.Ioc 0 2026 | 42 ∣ d} : Finset ℕ) : Set ℕ) := by
    ext d
    simp [Nat.lt_iff_add_one_le]
  rw [h, Set.ncard_coe_finset, Nat.Ioc_filter_dvd_card_eq_div]

/-- (7) 1 ≦ d ≦ 2026 における |zᵈ + wᵈ| の最大値は (ち) 2 で，|zᵈ + wᵈ| = 2 を満たす d の個数は
(つ) 48。 -/
theorem part7 :
    IsGreatest ((fun d : ℕ ↦ ‖z ^ d + w ^ d‖) '' Set.Icc 1 2026) 2 ∧
      {d ∈ Set.Icc (1 : ℕ) 2026 | ‖z ^ d + w ^ d‖ = 2}.ncard = 48 := by
  refine ⟨⟨⟨42, by norm_num, (norm_eq_two_iff 42).2 dvd_rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨d, _, rfl⟩
    exact norm_le_two d
  · simp only [norm_eq_two_iff]
    exact ncard_multiples

namespace Alt.Substitution

/-- (3) 別解（置き換え）：√(n/10) < a < √((n + 1)/10) を満たす自然数 n は (さ) 15。
（t = a² - 1 とおくと a³ + a² - 2a - 1 = 0 は a(1 - t) = t となり，1 < a < √2 から
1/2 < t < 2 - √2 < 3/5。） -/
theorem part3 {a' : ℝ} (ha : (a' : ℂ) = a) :
    {n : ℕ | 1 ≤ n ∧ √(n / 10) < a' ∧ a' < √((n + 1) / 10)} = {15} := by
  obtain ⟨h₁, h₂⟩ := a'_bounds ha
  have h₀ : 0 < a' := by linarith
  have h₂' : a' ^ 2 < 2 := (Real.lt_sqrt h₀.le).1 h₂
  obtain ⟨t, ht⟩ : ∃ t, t = a' ^ 2 - 1 := ⟨_, rfl⟩
  have hat : a' * (1 - t) = t := by
    rw [ht]
    linear_combination -a'_cubic ha
  have ht₁ : 0 < 1 - t := by linarith
  have h₃ : 1 / 2 < t := by
    have := mul_lt_mul_of_pos_right h₁ ht₁
    linarith
  have h₄ : t < 3 / 5 := by
    have h₅ := mul_lt_mul_of_pos_right h₂ ht₁
    have h₆ : √2 < (3 / 2 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have h₇ := mul_lt_mul_of_pos_right h₆ ht₁
    linarith
  exact setOf_eq_fifteen h₀ (by linarith) (by linarith)

end Alt.Substitution

namespace Alt

/-- b = a² - 2（2倍角の公式。(1) (う) の z² + 1/z² = a² - 2）。 -/
theorem b_eq {a' : ℝ} (ha : (a' : ℂ) = a) : b = a' ^ 2 - 2 := by
  rw [b, a'_eq ha, show 4 / 7 * π = 2 * (2 / 7 * π) by ring, Real.cos_two_mul]
  ring

end Alt

namespace Alt.Factorization

/-- c = a(a² - 3)（3倍角の公式。(1) (え) の z³ + 1/z³ = a(a² - 3)）。 -/
theorem c_eq {a' : ℝ} (ha : (a' : ℂ) = a) : c = a' * (a' ^ 2 - 3) := by
  rw [c, a'_eq ha, show 6 / 7 * π = 3 * (2 / 7 * π) by ring, Real.cos_three_mul]
  ring

/-- (5) 別解（a の式に直して因数分解）：a，|b|，|c| を3辺の長さとする三角形は存在しない。
（a + |b| - |c| = a - b + c = (a - 1)(a² - 2) で，1 < a < √2 より負。） -/
theorem part5 {a' : ℝ} (ha : (a' : ℂ) = a) : ¬ ExistsTriangle a' |b| |c| := by
  obtain ⟨hcb, hb⟩ := c_lt_b_and_b_neg
  obtain ⟨h₁, h₂⟩ := a'_bounds ha
  have h₂' : a' ^ 2 < 2 := (Real.lt_sqrt (by linarith)).1 h₂
  apply not_existsTriangle_of_add_lt
  rw [abs_of_neg hb, abs_of_neg (hcb.trans hb), b_eq ha, c_eq ha]
  have : (a' - 1) * (a' ^ 2 - 2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linear_combination this

end Alt.Factorization

namespace Alt.UsePart3

/-- (5) 別解（(3) の評価を使う）：a，|b|，|c| を3辺の長さとする三角形は存在しない。
（a + b + c = -1 と b = a² - 2 より a + |b| - |c| = -2b - 1 = 3 - 2a² で，(3) の a² > 15/10 より負。） -/
theorem part5 {a' : ℝ} (ha : (a' : ℂ) = a) : ¬ ExistsTriangle a' |b| |c| := by
  obtain ⟨hcb, hb⟩ := c_lt_b_and_b_neg
  have hsum : a' + b + c = -1 := a'_eq ha ▸ vieta.1
  have h₁ : 15 / 10 < a' ^ 2 :=
    (Real.sqrt_lt' (by linarith [(a'_bounds ha).1])).1 (a'_bounds_tenth ha).1
  apply not_existsTriangle_of_add_lt
  rw [abs_of_neg hb, abs_of_neg (hcb.trans hb)]
  linarith [b_eq ha]

end Alt.UsePart3

namespace Alt.Projection

/-- 内積 OA→・OB→ = cos(π/14)（z³ の偏角は 12π/14，iz の偏角は 11π/14）。 -/
theorem inner_z_pow_three : inner ℝ (z ^ 3) (I * z) = Real.cos (π / 14) := by
  have h₁ : I * z = Real.cos (11 / 14 * π) + I * Real.sin (11 / 14 * π) := by
    rw [show 11 / 14 * π = 2 / 7 * π + π / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, z, ofReal_neg]
    linear_combination (Real.sin (2 / 7 * π) : ℂ) * I_sq
  rw [h₁, z_pow, show π / 14 = ((3 : ℕ) : ℝ) * (2 / 7 * π) - 11 / 14 * π by push_cast; ring,
    Real.cos_sub, Complex.inner]
  simp only [map_add, map_mul, conj_ofReal, conj_I, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im, neg_re, neg_im, I_re, I_im]
  ring

/-- B から直線 OA に下ろした垂線の足は cos(π/14)z³（OA = 1，内積 OA→・OB→ = cos(π/14)）。 -/
theorem foot_eq : (EuclideanGeometry.orthogonalProjection line[ℝ, (0 : ℂ), z ^ 3] (I * z) : ℂ) =
    Real.cos (π / 14) * z ^ 3 := by
  rw [EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
  constructor
  · have := AffineMap.lineMap_mem_affineSpan_pair (Real.cos (π / 14)) (0 : ℂ) (z ^ 3)
    simpa [AffineMap.lineMap_apply] using this
  · rw [direction_affineSpan, vectorSpan_pair_rev,
      Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, vsub_eq_sub, sub_zero,
      ← Complex.real_smul, inner_sub_right, inner_z_pow_three, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_z_pow]
    ring

/-- γ = 2cos(π/14)z³ - iz（線分 BC の中点が垂線の足）。 -/
theorem γ_eq : γ = ((2 * Real.cos (π / 14) : ℝ) : ℂ) * z ^ 3 - I * z := by
  rw [γ, EuclideanGeometry.reflection_apply', foot_eq]
  simp only [vsub_eq_sub, vadd_eq_add]
  push_cast
  ring

/-- (6) 別解（垂線の足）：実数 s，t を用いて γ = sz³ + tiz と表すと，(そ) s = a√(4 - a²)，(た) t = -1。
（∠AOB = 12π/14 - 11π/14 = π/14 より，B から直線 OA に下ろした垂線の足は cos(π/14)z³ で，
2cos(π/14) = 2sin(4π/7) = a√(4 - a²)。） -/
theorem part6 {a' : ℝ} (ha : (a' : ℂ) = a) (s t : ℝ) :
    γ = s * z ^ 3 + t * (I * z) ↔ s = a' * √(4 - a' ^ 2) ∧ t = -1 := by
  have hcos : a' * √(4 - a' ^ 2) = 2 * Real.cos (π / 14) := by
    rw [a'_mul_sqrt ha, show 4 / 7 * π = π / 14 + π / 2 by ring, Real.sin_add_pi_div_two]
  rw [hcos, γ_eq]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := coeffs_eq (s := 2 * Real.cos (π / 14)) (t := -1) (s' := s) (t' := t) (by
      rw [← h]
      push_cast
      ring)
    exact ⟨h₁.symm, h₂.symm⟩
  · rintro ⟨rfl, rfl⟩
    push_cast
    ring

end Alt.Projection

namespace Alt.NormSq

/-- |zᵈ + wᵈ|² = 2 + 2cos(dπ/21)（|zᵈ + wᵈ|² = |zᵈ|² + zᵈ・w̄ᵈ + z̄ᵈ・wᵈ + |wᵈ|² で，z̄w の偏角は π/21）。 -/
theorem norm_sq_eq (d : ℕ) : ‖z ^ d + w ^ d‖ ^ 2 = 2 + 2 * Real.cos (d * π / 21) := by
  rw [← Complex.normSq_eq_norm_sq, z_pow_eq_exp, w_pow_eq_exp, Complex.exp_mul_I,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
    show d * π / 21 = d * (π / 3) - d * (2 / 7 * π) by ring, Real.cos_sub, Complex.normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  linear_combination Real.sin_sq_add_cos_sq (d * (2 / 7 * π)) +
    Real.sin_sq_add_cos_sq (d * (π / 3))

/-- |zᵈ + wᵈ| ≦ 2（cos(dπ/21) ≦ 1）。 -/
theorem norm_le_two (d : ℕ) : ‖z ^ d + w ^ d‖ ≤ 2 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [norm_sq_eq]
  linarith [Real.cos_le_one (d * π / 21)]

/-- |zᵈ + wᵈ| = 2 となるのは cos(dπ/21) = 1，すなわち d が 42 の倍数のとき。 -/
theorem norm_eq_two_iff (d : ℕ) : ‖z ^ d + w ^ d‖ = 2 ↔ 42 ∣ d := by
  have h : ‖z ^ d + w ^ d‖ = 2 ↔ Real.cos (d * π / 21) = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq]
    constructor <;> intro h <;> linarith
  rw [h, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h₂ : (d : ℝ) = 42 * n := by
      refine mul_right_cancel₀ pi_ne_zero ?_
      linear_combination -21 * hn
    exact Int.natCast_dvd_natCast.1 ⟨n, by exact_mod_cast h₂⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- (7) 別解（|zᵈ + wᵈ|² を計算）：1 ≦ d ≦ 2026 における |zᵈ + wᵈ| の最大値は (ち) 2 で，
|zᵈ + wᵈ| = 2 を満たす d の個数は (つ) 48。（|zᵈ + wᵈ|² = 2 + 2cos(dπ/21)。） -/
theorem part7 :
    IsGreatest ((fun d : ℕ ↦ ‖z ^ d + w ^ d‖) '' Set.Icc 1 2026) 2 ∧
      {d ∈ Set.Icc (1 : ℕ) 2026 | ‖z ^ d + w ^ d‖ = 2}.ncard = 48 := by
  refine ⟨⟨⟨42, by norm_num, (norm_eq_two_iff 42).2 dvd_rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨d, _, rfl⟩
    exact norm_le_two d
  · simp only [norm_eq_two_iff]
    exact ncard_multiples

end Alt.NormSq

end NyushiMath.Keio.Y2026.Medicine.Problem03
