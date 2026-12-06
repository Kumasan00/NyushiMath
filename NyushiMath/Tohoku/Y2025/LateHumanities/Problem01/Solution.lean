module

public import Mathlib
public import NyushiMath.Tohoku.Y2025.Common.GcdSolutions.Solution

/-!
# 東北大学 2025年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateHumanities/Problem01/README.md)

後期 理系 第1問と共通。設定と証明は `NyushiMath.Tohoku.Y2025.Common.GcdSolutions` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateHumanities.Problem01

open NyushiMath.Tohoku.Y2025.Common.GcdSolutions

/-- (1) a と b の最大公約数は d = 199。 -/
theorem part1 : d = 199 :=
  Common.GcdSolutions.part1

/-- (2) ax + by = d と |2x + y| ≤ 400 を同時に満たす整数の組 (x, y) の総数は 38。 -/
theorem part2 : solutions.ncard = 38 :=
  Common.GcdSolutions.part2

end NyushiMath.Tohoku.Y2025.LateHumanities.Problem01
