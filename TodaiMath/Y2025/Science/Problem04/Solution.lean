module

public import Mathlib

/-!
# 2025年度入試 理科 第4問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem04/README.md)

平方数（0 以上の整数の2乗）であることは `ℤ` 上の `IsSquare` で表す。
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem04

/-- f_a(x) = x² + x - a。 -/
def f (a : ℕ) (x : ℤ) : ℤ := x ^ 2 + x - a

/-- f_a(n) が平方数となる正の整数 n の個数 N_a。 -/
noncomputable def N (a : ℕ) : ℕ := {n : ℕ | 0 < n ∧ IsSquare (f a n)}.ncard

/-- (1) f_a(n) が平方数ならば n ≤ a。 -/
theorem part1 (a n : ℕ) (ha : 0 < a) (hn : 0 < n) (h : IsSquare (f a n)) : n ≤ a := by
  sorry

/-- (2) N_a = 1 と 4a + 1 が素数であることは同値。 -/
theorem part2 (a : ℕ) (ha : 0 < a) : N a = 1 ↔ (4 * a + 1).Prime := by
  sorry

end TodaiMath.Y2025.Science.Problem04
