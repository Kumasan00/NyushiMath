module

public import Mathlib

/-!
# 京都大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem04

/-- 数列 aₙ = Σ_{k=1}^{n} [log₃ k]。[x]（x 以下の最大の整数）は `Int.floor`。 -/
noncomputable def a (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, ⌊Real.logb 3 k⌋

/-- (1) a₂₆ = 42。 -/
theorem part1 : a 26 = 42 := by
  sorry

/-- (2) m = 3ᴺ - 1 のとき，aₘ = ((2N - 3)·3ᴺ + 3)/2。 -/
theorem part2 (N : ℕ) (hN : 0 < N) (m : ℕ) (hm : m = 3 ^ N - 1) :
    (a m : ℝ) = ((2 * N - 3) * 3 ^ N + 3) / 2 := by
  sorry

end NyushiMath.Kyoto.Y2026.Humanities.Problem04
