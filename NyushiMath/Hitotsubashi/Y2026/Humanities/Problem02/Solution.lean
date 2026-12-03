module

public import Mathlib

/-!
# 一橋大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem02

/-- 数列 {aₙ} の定義：a₁ = √2，a₂ = √5，a_{n+2} = a_{n+1} aₙ² (n = 1, 2, 3, …)。 -/
def SeqA (a : ℕ → ℝ) : Prop :=
  a 1 = Real.sqrt 2 ∧ a 2 = Real.sqrt 5 ∧ ∀ n ≥ 1, a (n + 2) = a (n + 1) * a n ^ 2

/-- aₙ ≥ 10²⁰²⁶ となる最小の n は 15 である。 -/
theorem main (a : ℕ → ℝ) (ha : SeqA a) :
    IsLeast {n : ℕ | 1 ≤ n ∧ a n ≥ 10 ^ 2026} 15 := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem02
