module

public import Mathlib

/-!
# 東北大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem03

open Real

/-- 実数全体を定義域とする関数 f(x)：|x| ≤ 1 のとき 8x³ - 6x² + 2，|x| > 1 のとき
3x⁴ + ax³ + bx² + cx + d。 -/
noncomputable def f (a b c d : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 8 * x ^ 3 - 6 * x ^ 2 + 2 else 3 * x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d

/-- (2) の対象：f(x) の最小値を与える x。 -/
def IsMinimizer (a b c d x : ℝ) : Prop := IsLeast (Set.range (f a b c d)) (f a b c d x)

/-- (1) f がすべての x で微分可能であるのは，a = 8，b = -12，c = 0，d = 5 のときに限る。 -/
theorem part1 (a b c d : ℝ) :
    Differentiable ℝ (f a b c d) ↔ a = 8 ∧ b = -12 ∧ c = 0 ∧ d = 5 := by
  sorry

/-- (2) f がすべての x で微分可能であるとき，f(x) の最小値は -39 - 24√3，それを与える x の値は
-1 - √3。 -/
theorem part2 (a b c d : ℝ) (h : Differentiable ℝ (f a b c d)) :
    IsLeast (Set.range (f a b c d)) (-39 - 24 * √3) ∧
      ∀ x, IsMinimizer a b c d x ↔ x = -1 - √3 := by
  sorry

end NyushiMath.Tohoku.Y2026.Science.Problem03
