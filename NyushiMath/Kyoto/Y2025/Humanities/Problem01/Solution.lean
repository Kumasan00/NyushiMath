module

public import Mathlib

/-!
# 京都大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem01

/-- 問1 実数 x, y, z が 2025^x = 3^y = 5^z を満たすならば，2xy + 4xz - yz = 0。 -/
theorem part1 (x y z : ℝ) (h₁ : (2025 : ℝ) ^ x = 3 ^ y) (h₂ : (3 : ℝ) ^ y = 5 ^ z) :
    2 * x * y + 4 * x * z - y * z = 0 := by
  sorry

/-- 問2 n⁴ + 6n² + 23 が n² + n + 3 で割り切れる正の整数 n は 1, 2, 11 である。 -/
theorem part2 (n : ℕ) :
    (0 < n ∧ n ^ 2 + n + 3 ∣ n ^ 4 + 6 * n ^ 2 + 23) ↔ n ∈ ({1, 2, 11} : Set ℕ) := by
  sorry

end NyushiMath.Kyoto.Y2025.Humanities.Problem01
