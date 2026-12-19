module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Science.Problem04

open Real

/-- (1) 実数 x に対して，eˣ ≧ x + 1。 -/
theorem part1 (x : ℝ) : x + 1 ≤ exp x := by
  sorry

/-- 数列 {aₙ} の定義：a₁ = 1，aₙ = n/(n - 1) · (1 - 1/(3n))³ · a_{n-1} (n = 2, 3, 4, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ ∀ n ≥ 2, a n = (n : ℝ) / (n - 1) * (1 - 1 / (3 * n)) ^ 3 * a (n - 1)

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  sorry

/-- (2) (i) n = 2, 3, 4, … に対して，1 < aₙ/a_{n-1} < e^{1/(3n(n-1))}。 -/
theorem part2_1 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 2 ≤ n) :
    1 < a n / a (n - 1) ∧ a n / a (n - 1) < exp (1 / (3 * n * (n - 1))) := by
  sorry

/-- (2) (ii) n = 1, 2, 3, … に対して，1 ≦ aₙ < e^{1/3}。 -/
theorem part2_2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ a n ∧ a n < exp (1 / 3) := by
  sorry

end NyushiMath.YNU.Y2025.Science.Problem04
