module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateScience.Problem04

/-- aₙ = [∛n + 1/3]（[x] は x 以下の最大の整数）。n = 1, 2, 3, … で用いる。 -/
noncomputable def a (n : ℕ) : ℤ := ⌊(n : ℝ) ^ (1 / 3 : ℝ) + 1 / 3⌋

/-- bₙ = n + aₙ²。n = 1, 2, 3, … で用いる。 -/
noncomputable def b (n : ℕ) : ℤ := n + a n ^ 2

/-- (1) b₁ = 2，b₂ = 3，b₃ = 4。 -/
theorem part1 : b 1 = 2 ∧ b 2 = 3 ∧ b 3 = 4 := by
  sorry

/-- (2) bₙ₊₁ ≥ bₙ + 6 をみたす最小の n は 18。 -/
theorem part2 : IsLeast {n : ℕ | 1 ≤ n ∧ b (n + 1) ≥ b n + 6} 18 := by
  sorry

/-- (3) n ≥ 1 のとき (aₙ - 1/3)³ ≤ n < (aₙ + 2/3)³。 -/
theorem part3 (n : ℕ) (hn : 1 ≤ n) :
    ((a n : ℝ) - 1 / 3) ^ 3 ≤ n ∧ (n : ℝ) < ((a n : ℝ) + 2 / 3) ^ 3 := by
  sorry

/-- (4) n ≥ 1 のとき bₙ は立方数（整数の 3 乗）でない。 -/
theorem part4 (n : ℕ) (hn : 1 ≤ n) : ¬∃ m : ℤ, b n = m ^ 3 := by
  sorry

end NyushiMath.YNU.Y2025.LateScience.Problem04
