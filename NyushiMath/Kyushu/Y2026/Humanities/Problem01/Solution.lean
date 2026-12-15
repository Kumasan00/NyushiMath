module

public import Mathlib

/-!
# 九州大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Humanities.Problem01

open MeasureTheory

/-- (1) の関数 f(x) = 2x³ + 3x² - 36x + 1。 -/
def f (x : ℝ) : ℝ := 2 * x ^ 3 + 3 * x ^ 2 - 36 * x + 1

/-- (1) f が極大値をとるのは x = -3 のときだけで極大値は 82，極小値をとるのは x = 2 のときだけで
極小値は -43。 -/
theorem part1 :
    {x | IsLocalMax f x} = {-3} ∧ {x | IsLocalMin f x} = {2} ∧ f (-3) = 82 ∧ f 2 = -43 := by
  sorry

/-- 曲線 C: y = |x² - 1|。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = |p.1 ^ 2 - 1|}

/-- 直線 l：点 (-1, 0) を通り，傾きが 1 の直線。 -/
def l : Set (ℝ × ℝ) := {p | p.2 = 1 * (p.1 - (-1)) + 0}

/-- C と l で囲まれる領域：C 上にも l 上にもない点のうち，C と l を横切らずに行ける範囲
（C と l の和集合の補集合の連結成分）が有界であるもの全体。境界は含めない（面積は変わらない）。 -/
def enclosed : Set (ℝ × ℝ) :=
  {p | p ∉ C ∪ l ∧ Bornology.IsBounded (connectedComponentIn (C ∪ l)ᶜ p)}

/-- (2) C と l で囲まれる領域の面積は 13/6。 -/
theorem part2 : (volume enclosed).toReal = 13 / 6 := by
  sorry

end NyushiMath.Kyushu.Y2026.Humanities.Problem01
