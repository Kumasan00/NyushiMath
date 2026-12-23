module

public import Mathlib

/-!
# 浜松医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2025.Medicine.Problem04

/-- p(n)：n より大きく n + 50 より小さい素数の個数。 -/
def p (n : ℕ) : ℕ := {q ∈ Finset.Ioo n (n + 50) | q.Prime}.card

/-- (1) p(1) = 15 である。 -/
theorem part1 : p 1 = 15 := by
  sorry

/-- (2) p(50! + 1) = 0 である。 -/
theorem part2 : p (Nat.factorial 50 + 1) = 0 := by
  sorry

/-- (3) すべての自然数 n に対して |p(n) - p(n + 1)| ≦ 1 である。 -/
theorem part3 {n : ℕ} (hn : 1 ≤ n) : |(p n : ℤ) - p (n + 1)| ≤ 1 := by
  sorry

/-- (4) p(n) = 1 となる自然数 n が存在する。 -/
theorem part4 : ∃ n, 1 ≤ n ∧ p n = 1 := by
  sorry

end NyushiMath.HamamatsuMed.Y2025.Medicine.Problem04
