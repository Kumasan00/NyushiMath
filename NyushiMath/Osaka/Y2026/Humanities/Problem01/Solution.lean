module

public import Mathlib

/-!
# 大阪大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Humanities.Problem01

/-- 正の実数の列 {aₙ} の定義：a₁ = 1，a₂ = 2，a_{n+2} = 3ⁿ a_{n+1}² / aₙ (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < a n) ∧ a 1 = 1 ∧ a 2 = 2 ∧
    ∀ n ≥ 1, a (n + 2) = 3 ^ n * a (n + 1) ^ 2 / a n

/-- bₙ = log₂ a_{n+1} - log₂ aₙ (n = 1, 2, 3, …)。 -/
noncomputable def b (a : ℕ → ℝ) (n : ℕ) : ℝ := Real.logb 2 (a (n + 1)) - Real.logb 2 (a n)

/-- (1) bₙ = 1 + n(n - 1)/2 · log₂ 3。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a n = 1 + (n : ℝ) * (n - 1) / 2 * Real.logb 2 3 := by
  sorry

/-- (2) aₙ = 2^{n-1} · 3^{n(n-1)(n-2)/6}。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ (n - 1) * (3 : ℝ) ^ ((n : ℝ) * (n - 1) * (n - 2) / 6) := by
  sorry

end NyushiMath.Osaka.Y2026.Humanities.Problem01
