module

public import Mathlib
public import NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint.Solution

/-!
# 京都大学 2025年度入試 文系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem05/README.md)

理系 第4問 (1) の前半と共通。設定と証明は `NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint` にある。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem05

open NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint

/-- 平面 LMN は s, t, u の値に無関係な一定の点を通る。 -/
theorem main (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) :
    ∃ P, IsFixedPoint O A B C P :=
  Common.PlaneFixedPoint.part1 O A B C h

end NyushiMath.Kyoto.Y2025.Humanities.Problem05
