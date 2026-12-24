module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 教育学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Education/Problem02/README.md)

多項式は実数係数の多項式 `ℝ[X]` とし，余りは Mathlib のモニック多項式による割り算の余り `%ₘ`
で表す（x² + x + 1 はモニックなので，これは F = gq + r，deg r < deg g を満たす r。
`f_pow_eq_g_mul_add_r` を参照）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Education.Problem02

open Polynomial

/-- 多項式 f(x) = x³ + x² + 3x + 1。 -/
noncomputable def f : ℝ[X] := X ^ 3 + X ^ 2 + 3 * X + 1

/-- 割る多項式 x² + x + 1。 -/
noncomputable def g : ℝ[X] := X ^ 2 + X + 1

/-- (f(x))ⁿ を x² + x + 1 で割ったときの余り r_n(x)。 -/
noncomputable def r (n : ℕ) : ℝ[X] := f ^ n %ₘ g

/-- (3) の条件：自然数 n，m（1 以上）について，|r_n(m)| は正の約数の個数が 4 の自然数 N である。 -/
def Cond (n m : ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ m ∧ ∃ N : ℕ, |(r n).eval (m : ℝ)| = N ∧ N.divisors.card = 4

/-- (3) の対象：条件を満たす自然数の組 (n, m) のうち，n + m を最小にするもの全体。 -/
def minimizers : Set (ℕ × ℕ) :=
  {p | Cond p.1 p.2 ∧ ∀ n m, Cond n m → p.1 + p.2 ≤ n + m}

/-- x² + x + 1 は最高次の係数が 1 の多項式（モニック）。 -/
theorem monic_g : g.Monic := by
  unfold g
  monicity!

/-- r_n(x) は (f(x))ⁿ を g(x) = x² + x + 1 で割った余り：商を q(x) とすると fⁿ = gq + r_n で，
r_n の次数は g の次数より小さい。 -/
theorem f_pow_eq_g_mul_add_r (n : ℕ) :
    f ^ n = g * (f ^ n /ₘ g) + r n ∧ (r n).degree < g.degree :=
  ⟨by rw [r, add_comm]; exact (modByMonic_add_div (f ^ n) g).symm,
    degree_modByMonic_lt _ monic_g⟩

/-- (1) r₁(x) = 2x + 1，r₂(x) = -3，r₃(x) = -6x - 3，r₄(x) = 9。 -/
theorem part1 : r 1 = 2 * X + 1 ∧ r 2 = -3 ∧ r 3 = -6 * X - 3 ∧ r 4 = 9 := by
  sorry

/-- (2) r_n(x) は，n が偶数のとき (-3)^(n/2)，n が奇数のとき (-3)^((n-1)/2) (2x + 1)。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (Even n → r n = (-3) ^ (n / 2)) ∧
      (Odd n → r n = (-3) ^ ((n - 1) / 2) * (2 * X + 1)) := by
  sorry

/-- (3) |r_n(m)| の正の約数の個数が 4 となる自然数 n，m のうち，n + m が最小となるのは
n = 3，m = 2 のときだけ。 -/
theorem part3 : minimizers = {(3, 2)} := by
  sorry

end NyushiMath.Waseda.Y2026.Education.Problem02
