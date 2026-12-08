module

public import Mathlib

/-!
# $a^2 + 2b^2 = c^2$ を満たす正の整数の組（東北大学 2026年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Common/WeightedPythagorean/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Common.WeightedPythagorean

/-- 条件：(a, b, c) は正の整数の組で，a² + 2b² = c² を満たす。 -/
def IsSolution (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + 2 * b ^ 2 = c ^ 2

/-- (1) (a, b, c) = (1, 2, 3) は a² + 2b² = c² を満たす正の整数の組である。 -/
theorem part1 : IsSolution 1 2 3 := by
  sorry

/-- (2) a² + 2b² = c² を満たす正の整数の組 (a, b, c) は無数に存在する。 -/
theorem part2 : {(a, b, c) : ℕ × ℕ × ℕ | IsSolution a b c}.Infinite := by
  sorry

/-- (3) a² + 2b² = c² を満たす正の整数の組では a + c と b は偶数であり，さらに a と c が偶数
ならば b は 4 の倍数である。 -/
theorem part3 (a b c : ℕ) (h : IsSolution a b c) :
    (Even (a + c) ∧ Even b) ∧ (Even a ∧ Even c → 4 ∣ b) := by
  sorry

end NyushiMath.Tohoku.Y2026.Common.WeightedPythagorean
