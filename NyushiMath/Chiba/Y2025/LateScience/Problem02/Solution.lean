module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem02

open Real

/-- 条件：0 < θ < π/2，cos θ + θ sin θ = a，a sin θ + (θ/π - cos θ) sin θ = 6θ/π²。 -/
def Cond (θ a : ℝ) : Prop :=
  0 < θ ∧ θ < π / 2 ∧ cos θ + θ * sin θ = a ∧
    a * sin θ + (θ / π - cos θ) * sin θ = 6 * θ / π ^ 2

/-- 条件を満たす θ，a が存在する：θ = arcsin(2/π)，a = cos θ + θ sin θ。 -/
theorem exists_cond : ∃ θ a, Cond θ a := by
  sorry

/-- (1) sin θ = 2/π。 -/
theorem part1 {θ a : ℝ} (h : Cond θ a) : sin θ = 2 / π := by
  sorry

/-- (2) a < 1.3。 -/
theorem part2 {θ a : ℝ} (h : Cond θ a) : a < 1.3 := by
  sorry

end NyushiMath.Chiba.Y2025.LateScience.Problem02
