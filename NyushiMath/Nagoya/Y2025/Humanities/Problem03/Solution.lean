module

public import Mathlib
public import NyushiMath.Nagoya.Y2025.Common.CoinFlips.Solution

/-!
# 名古屋大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Humanities/Problem03/README.md)

理系 第4問と共通。設定と証明は `NyushiMath.Nagoya.Y2025.Common.CoinFlips` にある。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Humanities.Problem03

open NyushiMath.Nagoya.Y2025.Common.CoinFlips

/-- (1) p₂ = 1/18。 -/
theorem part1 : p 2 = 1 / 18 :=
  Common.CoinFlips.part1

/-- (2) A = {②, ⑤}，B = {①, ③, ④, ⑥} と分ければよい。 -/
theorem part2 : groupings = {({c₂, c₅}, {c₁, c₃, c₄, c₆})} :=
  Common.CoinFlips.part2

/-- (3) p₄ = 7/162。 -/
theorem part3 : p 4 = 7 / 162 :=
  Common.CoinFlips.part3

end NyushiMath.Nagoya.Y2025.Humanities.Problem03
