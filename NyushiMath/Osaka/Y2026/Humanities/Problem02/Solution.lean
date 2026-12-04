module

public import Mathlib
public import NyushiMath.Osaka.Y2026.Common.CoplanarPoint.Solution

/-!
# 大阪大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Humanities/Problem02/README.md)

理系 第2問と共通。設定と証明は `NyushiMath.Osaka.Y2026.Common.CoplanarPoint` にある。
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Humanities.Problem02

open NyushiMath.Osaka.Y2026.Common.CoplanarPoint

/-- (1) AP→ = -2a→ + 4t² b→ + (2 - 8t²) c→。 -/
theorem part1 {t : ℝ} {O A B C D E P : Space} (h : Setting t O A B C D E P) :
    P - A = (-2 : ℝ) • (A - O) + (4 * t ^ 2) • (B - O) + (2 - 8 * t ^ 2) • (C - O) :=
  Common.CoplanarPoint.part1 h

/-- (2) |AP→| の最小値は √5 で，そのときの t の値は 1/2。 -/
theorem part2 {O A B C : Space} (h : Base O A B C) :
    IsLeast (values2 O A B C) √5 ∧ (∀ t, IsMinimizer2 O A B C t ↔ t = 1 / 2) :=
  Common.CoplanarPoint.part2 h

end NyushiMath.Osaka.Y2026.Humanities.Problem02
