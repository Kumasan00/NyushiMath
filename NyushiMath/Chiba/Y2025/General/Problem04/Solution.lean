module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem04

/-- 数列 {aₙ} の条件：a₁ = 10，a_{n+1} = (2/3)aₙ + 9/aₙ² (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 10 ∧ ∀ n ≥ 1, a (n + 1) = 2 / 3 * a n + 9 / a n ^ 2

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  sorry

/-- (1) すべての自然数 n に対して aₙ > 3。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 1, 3 < a n := by
  sorry

/-- (2) すべての自然数 n に対して a_{n+1} < aₙ。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 1, a (n + 1) < a n := by
  sorry

/-- (3) 2 以上のすべての自然数 n に対して aₙ - 3 < 7 · (2/3)^(n-1)。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 2, a n - 3 < 7 * (2 / 3 : ℝ) ^ (n - 1) := by
  sorry


end NyushiMath.Chiba.Y2025.General.Problem04
