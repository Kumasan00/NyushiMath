module

public import Mathlib

/-!
# 北海道大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Humanities.Problem03

/-- 数列 {aₙ} の定義：a₁ = 1，a₂ = 3，
(n + 1)a_{n+2} - (2n + 3)a_{n+1} + (n + 2)aₙ = 0 (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ a 2 = 3 ∧
    ∀ n : ℕ, 1 ≤ n → ((n : ℝ) + 1) * a (n + 2) - (2 * n + 3) * a (n + 1) + (n + 2) * a n = 0

/-- 条件を満たす数列が存在する：aₙ = n(n + 1)/2 は条件を満たす。 -/
theorem exists_seq : ∃ a, Seq a := by
  refine ⟨fun n ↦ (n : ℝ) * (n + 1) / 2, by norm_num, by norm_num, fun n _ ↦ ?_⟩
  push_cast
  ring

/-- (1) の bₙ = a_{n+1} - aₙ (n = 1, 2, 3, …)。 -/
def b (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n + 1) - a n

/-- (1) b_{n+1} = (n + 2)/(n + 1) · bₙ (n = 1, 2, 3, …)。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a (n + 1) = ((n : ℝ) + 2) / (n + 1) * b a n := by
  sorry

/-- (2) aₙ = n(n + 1)/2 (n = 1, 2, 3, …)。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (n : ℝ) * (n + 1) / 2 := by
  sorry

/-- (3) ∑_{n=1}^{225} 1/aₙ = 225/113。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) :
    ∑ n ∈ Finset.Icc 1 225, 1 / a n = 225 / 113 := by
  sorry

end NyushiMath.Hokkaido.Y2025.Humanities.Problem03
