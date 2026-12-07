module

public import Mathlib
public import NyushiMath.Tohoku.Y2026.Common.BinomialDigit.Solution

/-!
# 東北大学 2026年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateHumanities/Problem02/README.md)

後期 理系 第2問と共通。設定と証明は `NyushiMath.Tohoku.Y2026.Common.BinomialDigit` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateHumanities.Problem02

open NyushiMath.Tohoku.Y2026.Common.BinomialDigit

/-- (1) (1.001)¹⁰⁰⁰ > 2。 -/
theorem part1 : 2 < (1.001 : ℝ) ^ 1000 :=
  Common.BinomialDigit.part1

/-- (2) (1.001)¹⁰⁰² を小数で表したときの小数第 3000 位の数字（⌊(1.001)¹⁰⁰²·10³⁰⁰⁰⌋ を 10 で
割った余り）は 2。 -/
theorem part2 : ⌊(1.001 : ℝ) ^ 1002 * 10 ^ 3000⌋ % 10 = 2 :=
  Common.BinomialDigit.part2

end NyushiMath.Tohoku.Y2026.LateHumanities.Problem02
