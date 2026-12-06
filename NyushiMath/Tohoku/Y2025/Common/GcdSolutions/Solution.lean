module

public import Mathlib

/-!
# 最大公約数と不定方程式の整数解（東北大学 2025年度入試 後期 理系・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Common/GcdSolutions/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Common.GcdSolutions

/-- a = 31243。 -/
def a : ℤ := 31243

/-- b = 17711。 -/
def b : ℤ := 17711

/-- a と b の最大公約数 d。 -/
def d : ℕ := Int.gcd a b

/-- (2) の組全体：ax + by = d と |2x + y| ≤ 400 を同時に満たす整数の組 (x, y)。 -/
def solutions : Set (ℤ × ℤ) :=
  {p | a * p.1 + b * p.2 = d ∧ |2 * p.1 + p.2| ≤ 400}

/-- (1) a と b の最大公約数は d = 199。 -/
theorem part1 : d = 199 := by
  sorry

/-- (2) ax + by = d と |2x + y| ≤ 400 を同時に満たす整数の組 (x, y) の総数は 38。 -/
theorem part2 : solutions.ncard = 38 := by
  sorry

end NyushiMath.Tohoku.Y2025.Common.GcdSolutions
