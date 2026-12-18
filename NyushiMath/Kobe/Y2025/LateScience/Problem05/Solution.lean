module

public import Mathlib

/-!
# 神戸大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem05

open Real

/-- 条件：0 ≤ x ≤ π/2 を満たすすべての x について ax² ≤ 1 - cos x ≤ bx² が成り立つ。 -/
def Holds (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 (π / 2), a * x ^ 2 ≤ 1 - cos x ∧ 1 - cos x ≤ b * x ^ 2

/-- 条件を満たす組 (a, b) について，a の最大値は 4/π²，b の最小値は 1/2。 -/
theorem main :
    IsGreatest {a | ∃ b, Holds a b} (4 / π ^ 2) ∧ IsLeast {b | ∃ a, Holds a b} (1 / 2) := by
  sorry

end NyushiMath.Kobe.Y2025.LateScience.Problem05
