module

public import Mathlib

/-!
# さいころの出目で定まる整式（九州大学 2025年度入試 理系 第5問・文系 第4問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Common/DicePolynomial/README.md)

さいころ 1 個を 3 回続けて投げた結果は，出た目の組 (a, b, c) で表す。目の組は 6³ 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6³ で割ったものとする。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Common.DicePolynomial

/-- さいころ 1 個を 3 回続けて投げたときの目の組 (a, b, c) の全体：a, b, c はそれぞれ 1 以上
6 以下の整数。 -/
def outcomes : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (a, b, c) が事象 E を満たす確率：6³ 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t}.ncard / 6 ^ 3

/-- 整式 f(x) = (x² - ax + b)(x - c)（x は実数）。 -/
def f (a b c : ℕ) (x : ℝ) : ℝ := (x ^ 2 - a * x + b) * (x - c)

/-- (1) f(x) = 0 をみたす実数 x の個数が 1 個である確率は 13/27。 -/
theorem part1 : prob (fun (a, b, c) ↦ {x : ℝ | f a b c x = 0}.ncard = 1) = 13 / 27 := by
  sorry

/-- (2) f(x) = 0 をみたす自然数 x の個数が 3 個である確率は 5/54。 -/
theorem part2 : prob (fun (a, b, c) ↦ {n : ℕ | 1 ≤ n ∧ f a b c n = 0}.ncard = 3) = 5 / 54 := by
  sorry

end NyushiMath.Kyushu.Y2025.Common.DicePolynomial
