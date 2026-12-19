module

public import Mathlib

/-!
# 神戸大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem02

/-- 整数 a に対する x の 2 次関数 f(x) = a²x² - 2a(a - 1)x + 2。 -/
def f (a : ℤ) (x : ℝ) : ℝ := (a : ℝ) ^ 2 * x ^ 2 - 2 * a * (a - 1) * x + 2

/-- (1) a = 2 のとき，整数 n に対する f(n) の最小値は 2 で，そのときの n は 0，1。 -/
theorem part1 :
    IsLeast (Set.range fun n : ℤ ↦ f 2 n) 2 ∧ {n : ℤ | f 2 n = 2} = {0, 1} := by
  sorry

/-- (2) a > 0 のとき，整数 n に対する f(n) の最小値と，そのときの n は，a = 1 なら 2（n = 0），
a = 2 なら 2（n = 0，1），a ≥ 3 なら -a² + 2a + 2（n = 1）。 -/
theorem part2 (a : ℤ) (ha : 0 < a) :
    (a = 1 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) 2 ∧ {n : ℤ | f a n = 2} = {0}) ∨
    (a = 2 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) 2 ∧ {n : ℤ | f a n = 2} = {0, 1}) ∨
    (3 ≤ a ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-(a : ℝ) ^ 2 + 2 * a + 2) ∧
      {n : ℤ | f a n = -(a : ℝ) ^ 2 + 2 * a + 2} = {1}) := by
  sorry

/-- (3) a < 0 のとき，整数 n に対する f(n) の最小値と，そのときの n は，a = -1 なら -2（n = 2），
a = -2 なら -6（n = 1，2），a ≤ -3 なら -a² + 2a + 2（n = 1）。 -/
theorem part3 (a : ℤ) (ha : a < 0) :
    (a = -1 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-2) ∧ {n : ℤ | f a n = -2} = {2}) ∨
    (a = -2 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-6) ∧ {n : ℤ | f a n = -6} = {1, 2}) ∨
    (a ≤ -3 ∧ IsLeast (Set.range fun n : ℤ ↦ f a n) (-(a : ℝ) ^ 2 + 2 * a + 2) ∧
      {n : ℤ | f a n = -(a : ℝ) ^ 2 + 2 * a + 2} = {1}) := by
  sorry

end NyushiMath.Kobe.Y2025.LateScience.Problem02
