module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第5問 [II]

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem05II/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem05II

open Real

/-- (1) の数列：0 以上の整数 n に対し a_n = ∫_0^1 t^(4n) / (t² + 1) dt。 -/
noncomputable def a (n : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ (4 * n) / (t ^ 2 + 1)

/-- (1) a_{n+1} - a_n = -2 / ((4n + 1)(4n + 3)) である。 -/
theorem part1 (n : ℕ) : a (n + 1) - a n = -2 / ((4 * (n : ℝ) + 1) * (4 * n + 3)) := by
  sorry

/-- (2) 正の整数 n について 0 < π - Σ_{k=1}^n 8 / ((4k - 3)(4k - 1)) < 1/n が成り立つ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    0 < π - ∑ k ∈ Finset.Icc 1 n, 8 / ((4 * (k : ℝ) - 3) * (4 * k - 1)) ∧
      π - ∑ k ∈ Finset.Icc 1 n, 8 / ((4 * (k : ℝ) - 3) * (4 * k - 1)) < 1 / (n : ℝ) := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem05II
