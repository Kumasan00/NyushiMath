module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem04

/-- 条件 (i)：m が 2 以上の整数ならば，n は m³ で割り切れない。 -/
def CondI (n : ℤ) : Prop := ∀ m : ℤ, 2 ≤ m → ¬m ^ 3 ∣ n

/-- 等式 (∗)：y² = x³ + nx かつ x⁴ - 2nx² + n² = 0。 -/
def Star (n : ℤ) (x y : ℚ) : Prop :=
  y ^ 2 = x ^ 3 + n * x ∧ x ^ 4 - 2 * n * x ^ 2 + n ^ 2 = 0

/-- 条件 (ii)：ある有理数の組 (x, y) に対し，(∗) が成り立つ。 -/
def CondII (n : ℤ) : Prop := ∃ x y : ℚ, Star n x y

/-- (1) 有理数 r について，r² が整数ならば r も整数である。 -/
theorem part1 (r : ℚ) (h : ∃ k : ℤ, r ^ 2 = k) : ∃ m : ℤ, r = m := by
  sorry

/-- (2) (i)，(ii) をともに満たす整数 n は 4 だけで，そのような n に対し (∗) を満たす有理数の組
(x, y) は (2, 4)，(2, -4)。 -/
theorem part2 :
    {n : ℤ | CondI n ∧ CondII n} = {4} ∧
      ∀ n : ℤ, CondI n → CondII n → {p : ℚ × ℚ | Star n p.1 p.2} = {(2, 4), (2, -4)} := by
  sorry

end NyushiMath.Tohoku.Y2026.LateScience.Problem04
