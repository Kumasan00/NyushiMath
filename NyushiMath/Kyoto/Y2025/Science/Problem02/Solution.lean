module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem02

/-- 正の整数 x, y, z を用いて N = 9z² = x⁶ + y⁴ と表される正の整数 N 全体。 -/
def numbers : Set ℕ :=
  {N | 0 < N ∧ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ N = 9 * z ^ 2 ∧ 9 * z ^ 2 = x ^ 6 + y ^ 4}

/-- N の最小値は 2025 である。 -/
theorem main : IsLeast numbers 2025 := by
  sorry

end NyushiMath.Kyoto.Y2025.Science.Problem02
