module

public import Mathlib
public import NyushiMath.Tokyo.Y2026.Common.CubicTangents.Solution

/-!
# 東京大学 2026年度入試 理科 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Science/Problem04/README.md)

文科 第4問 (2)(3) と共通。設定と証明は `NyushiMath.Tokyo.Y2026.Common.CubicTangents` にある。
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Science.Problem04

open NyushiMath.Tokyo.Y2026.Common.CubicTangents Real

/-- (1) 条件 (∗) を満たす P, Q が存在する k の範囲は k > √3/3。 -/
theorem part1 (k : ℝ) : (∃ p q, Cond k p q) ↔ k ∈ Set.Ioi (√3 / 3) :=
  Common.CubicTangents.part1 k

/-- (2) S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。 -/
theorem part2 (k : ℝ) (hk : √3 / 3 < k) :
    (∃ M m, IsGreatest (areaValues k) M ∧ IsLeast (areaValues k) m ∧ M = 4 * m) ↔
      k = 5 * √3 / 12 :=
  Common.CubicTangents.part2 k hk

end NyushiMath.Tokyo.Y2026.Science.Problem04
