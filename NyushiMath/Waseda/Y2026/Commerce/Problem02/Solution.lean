module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 商学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Commerce/Problem02/README.md)

数列 {aₙ} を `a : ℕ → ℝ` の `a 1`，`a 2`，`a 3`，… で表す（`a 0` は使わない）。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Commerce.Problem02

/-- 数列の条件：整数 c を初項とし，n²aₙ₊₁ = (n + 1)²aₙ - 26n(n + 1)（n = 1, 2, 3, …）。 -/
def IsSeq (c : ℤ) (a : ℕ → ℝ) : Prop :=
  a 1 = c ∧ ∀ n : ℕ, 1 ≤ n → n ^ 2 * a (n + 1) = (n + 1) ^ 2 * a n - 26 * n * (n + 1)

/-- (1) 一般項は aₙ = (c - 26)n² + 26n。 -/
theorem part1 {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (c - 26) * n ^ 2 + 26 * n := by
  sorry

/-- (2) 最大の項が 56 であるのは c = 23 のとき。 -/
theorem part2 {c : ℤ} {a : ℕ → ℝ} (ha : IsSeq c a) :
    IsGreatest {x | ∃ n, 1 ≤ n ∧ x = a n} 56 ↔ c = 23 := by
  sorry

end NyushiMath.Waseda.Y2026.Commerce.Problem02
