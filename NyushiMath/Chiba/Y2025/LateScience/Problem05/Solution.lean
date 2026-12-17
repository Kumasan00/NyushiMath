module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem05

open Real

/-- (1) n を自然数，a > 1/(2nπ) とするとき，2nπ < x < (2n + 1/2)π と a cos x = 1/x を
ともに満たす実数 x はただ一つ存在する。 -/
theorem part1 {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 1 / (2 * n * π) < a) :
    ∃! x : ℝ, (2 * n * π < x ∧ x < (2 * n + 1 / 2) * π) ∧ a * cos x = 1 / x := by
  sorry

/-- (2) sin(πx/2) = log₂₀₂₅ x を満たす正の実数 x の個数は 1013。 -/
theorem part2 : {x : ℝ | 0 < x ∧ sin (π / 2 * x) = logb 2025 x}.encard = 1013 := by
  sorry

end NyushiMath.Chiba.Y2025.LateScience.Problem05
