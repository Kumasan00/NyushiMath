module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 社会科学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SocialSciences/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SocialSciences.Problem02

/-- 数列 {bₙ} は {aₙ} の階差数列：bₙ = a_{n+1} - aₙ (n = 1, 2, 3, …)。 -/
def IsDiff (a b : ℕ → ℝ) : Prop := ∀ n ≥ 1, b n = a (n + 1) - a n

/-- (1) aₙ = -1/n のとき，bₙ = 1/(n(n + 1))。 -/
theorem part1 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : ∀ n ≥ 1, a n = -1 / (n : ℝ))
    {n : ℕ} (hn : 1 ≤ n) : b n = 1 / ((n : ℝ) * (n + 1)) := by
  sorry

/-- (2) bₙ = 1/(n(n + 1))，a₁ = 1 のとき，aₙ = 2 - 1/n。 -/
theorem part2 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1)
    (hb : ∀ n ≥ 1, b n = 1 / ((n : ℝ) * (n + 1))) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 - 1 / (n : ℝ) := by
  sorry

/-- (3) b₁ = 1，bₙ = n(n + 1) (n ≧ 2)，a₁ = 1 のとき，a₁ = 1，aₙ = n(n - 1)(n + 1)/3 (n ≧ 2)。 -/
theorem part3 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1) (hb₁ : b 1 = 1)
    (hb : ∀ n ≥ 2, b n = (n : ℝ) * (n + 1)) {n : ℕ} (hn : 1 ≤ n) :
    a n = if n = 1 then 1 else 1 / 3 * (n : ℝ) * (n - 1) * (n + 1) := by
  sorry

end NyushiMath.Waseda.Y2025.SocialSciences.Problem02
