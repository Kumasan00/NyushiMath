module

public import Mathlib

/-!
# 大阪大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Science/Problem05/README.md)

さいころ 1 個を 3 回投げた結果は，出た目の組 (a, b, c) で表す。目の組は 6³ 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6³ で割ったものとする。
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Science.Problem05

/-- さいころ 1 個を 3 回投げたときの目の組 (a, b, c) の全体：a, b, c はそれぞれ 1 以上 6 以下の
整数。 -/
def outcomes : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (a, b, c) が事象 E を満たす確率：6³ 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t}.ncard / 6 ^ 3

/-- m：a, b, c のなかで最大の数。 -/
def m (a b c : ℕ) : ℕ := max a (max b c)

/-- x = (a + b + c)² / (3abc)（有理数として計算する）。 -/
def x (a b c : ℕ) : ℚ := ((a + b + c) ^ 2 : ℚ) / (3 * a * b * c)

/-- (1) a = b = c であって，x が整数である確率は 1/108。 -/
theorem part1 : prob (fun (a, b, c) ↦ a = b ∧ b = c ∧ ∃ n : ℤ, x a b c = n) = 1 / 108 := by
  sorry

/-- (2) m = 6 であって，x が整数である確率は 1/36。 -/
theorem part2 : prob (fun (a, b, c) ↦ m a b c = 6 ∧ ∃ n : ℤ, x a b c = n) = 1 / 36 := by
  sorry

/-- (3) m が偶数であったとき，x が整数である条件つき確率は 1/15。 -/
theorem part3 :
    prob (fun (a, b, c) ↦ Even (m a b c) ∧ ∃ n : ℤ, x a b c = n) /
      prob (fun (a, b, c) ↦ Even (m a b c)) = 1 / 15 := by
  sorry

end NyushiMath.Osaka.Y2026.Science.Problem05
