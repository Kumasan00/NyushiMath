module

public import Mathlib

/-!
# 東北大学 2025年度入試 後期 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateScience/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateScience.Problem06

open scoped Nat

/-- (1) n ≥ 3，2 ≤ r ≤ n のとき，ₙCᵣ / nʳ < 1 / r!。 -/
theorem part1 (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr₁ : 2 ≤ r) (hr₂ : r ≤ n) :
    (n.choose r : ℝ) / (n : ℝ) ^ r < 1 / (r ! : ℝ) := by
  sorry

/-- (2) n ≥ 3 のとき，(1 + 1/n)ⁿ < 1 + 1 + 1/2! + … + 1/n!（右辺は k = 0, 1, …, n にわたる
1/k! の和）。 -/
theorem part2 (n : ℕ) (hn : 3 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < ∑ k ∈ Finset.range (n + 1), 1 / (k ! : ℝ) := by
  sorry

/-- (3) n ≥ 3 のとき，(1 + 1/n)ⁿ < (1/4)(11 - 1/3ⁿ⁻²)。 -/
theorem part3 (n : ℕ) (hn : 3 ≤ n) :
    (1 + 1 / (n : ℝ)) ^ n < 1 / 4 * (11 - 1 / (3 : ℝ) ^ (n - 2)) := by
  sorry

end NyushiMath.Tohoku.Y2025.LateScience.Problem06
