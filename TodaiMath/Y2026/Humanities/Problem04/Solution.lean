module

public import TodaiMath.Y2026.Common.CubicTangents.Solution

/-!
# 2026年度入試 文科 第4問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Humanities/Problem04/README.md)

(2)(3) は理科 第4問 (1)(2) と共通。設定と証明は `TodaiMath.Y2026.Common.CubicTangents` にある。
-/

@[expose] public section

namespace TodaiMath.Y2026.Humanities.Problem04

open TodaiMath.Y2026.Common.CubicTangents Real

/-- (1) -π/2 < θ < π/6 のとき tan(θ + π/3) = (tan θ + √3)/(1 - √3 tan θ)。 -/
theorem part1 (θ : ℝ) (h₀ : -(π / 2) < θ) (h₁ : θ < π / 6) :
    tan (θ + π / 3) = (tan θ + √3) / (1 - √3 * tan θ) := by
  sorry

/-- (2) 条件 (∗) を満たす P, Q が存在する k の範囲は k > √3/3。 -/
theorem part2 (k : ℝ) : (∃ p q, Cond k p q) ↔ k ∈ Set.Ioi (√3 / 3) :=
  Common.CubicTangents.part1 k

/-- (3) S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。 -/
theorem part3 (k : ℝ) (hk : √3 / 3 < k) :
    (∃ M m, IsGreatest {S | ∃ p q, Cond k p q ∧ area k p q = S} M ∧
        IsLeast {S | ∃ p q, Cond k p q ∧ area k p q = S} m ∧ M = 4 * m) ↔
      k = 5 * √3 / 12 :=
  Common.CubicTangents.part2 k hk

end TodaiMath.Y2026.Humanities.Problem04
