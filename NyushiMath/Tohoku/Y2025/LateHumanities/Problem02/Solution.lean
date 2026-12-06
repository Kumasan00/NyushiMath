module

public import Mathlib
public import NyushiMath.Tohoku.Y2025.Common.SectorColoring.Solution

/-!
# 東北大学 2025年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateHumanities/Problem02/README.md)

後期 理系 第2問と共通。設定と証明は `NyushiMath.Tohoku.Y2025.Common.SectorColoring` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateHumanities.Problem02

open NyushiMath.Tohoku.Y2025.Common.SectorColoring

/-- (1) a_2 = 4，a_3 = 12，a_4 = 52，a_5 = 204。 -/
theorem part1 : a 2 = 4 ∧ a 3 = 12 ∧ a 4 = 52 ∧ a 5 = 204 :=
  Common.SectorColoring.part1

/-- (2) n ≥ 2 のとき a_n = (4ⁿ + 4·(-1)ⁿ)/5。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = (4 ^ n + 4 * (-1) ^ n) / 5 :=
  Common.SectorColoring.part2 n hn

end NyushiMath.Tohoku.Y2025.LateHumanities.Problem02
