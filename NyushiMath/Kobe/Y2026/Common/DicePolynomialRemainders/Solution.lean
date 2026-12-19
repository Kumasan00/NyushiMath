module

public import Mathlib

/-!
# さいころで定めた多項式の余り（神戸大学 2026年度入試 理系 第1問 (1)(2)・文系 第2問 (1)(2)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Common/DicePolynomialRemainders/README.md)

さいころ 1 個を 3 回続けて投げた結果は，出た目の組 (a, b, c) で表す。目の組は 6³ 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6³ で割ったものとする。
多項式は実数係数の多項式 `ℝ[X]` とし，余りは Mathlib のモニック多項式による割り算の余り `%ₘ`
で表す（g(x) はモニックなので，これは f = gq + r，deg r < deg g を満たす r。
`f_eq_g_mul_add_r` を参照）。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders

open Polynomial

/-- さいころ 1 個を 3 回続けて投げたときの目の組 (a, b, c) の全体：a, b, c はそれぞれ 1 以上
6 以下の整数。 -/
def outcomes : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (a, b, c) が事象 E を満たす確率：6³ 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t}.ncard / 6 ^ 3

/-- 多項式 f(x) = 2x³ + ax² + 3x + b。 -/
noncomputable def f (a b : ℕ) : ℝ[X] := 2 * X ^ 3 + C (a : ℝ) * X ^ 2 + 3 * X + C (b : ℝ)

/-- 多項式 g(x) = x² + cx + 1。 -/
noncomputable def g (c : ℕ) : ℝ[X] := X ^ 2 + C (c : ℝ) * X + 1

/-- f(x) を g(x) で割ったときの余り r(x)。 -/
noncomputable def r (a b c : ℕ) : ℝ[X] := f a b %ₘ g c

/-- g(x) = x² + cx + 1 は最高次の係数が 1 の多項式（モニック）。 -/
theorem monic_g (c : ℕ) : (g c).Monic := by
  unfold g
  monicity!

/-- r(x) は f(x) を g(x) で割った余り：商を q(x) とすると f = gq + r で，r の次数は g の次数
より小さい。 -/
theorem f_eq_g_mul_add_r (a b c : ℕ) :
    f a b = g c * (f a b /ₘ g c) + r a b c ∧ (r a b c).degree < (g c).degree :=
  ⟨by rw [r, add_comm]; exact (modByMonic_add_div (f a b) (g c)).symm,
    degree_modByMonic_lt _ (monic_g c)⟩

/-- (1) r(x) が 0 である確率は 1/216。 -/
theorem part1 : prob (fun (a, b, c) ↦ r a b c = 0) = 1 / 216 := by
  sorry

/-- (2) r(x) が 0 でなく，かつ，r(x) の次数が 0 である確率は 5/216。 -/
theorem part2 : prob (fun (a, b, c) ↦ r a b c ≠ 0 ∧ (r a b c).natDegree = 0) = 5 / 216 := by
  sorry

end NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders
