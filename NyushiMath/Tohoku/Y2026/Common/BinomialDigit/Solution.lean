module

public import Mathlib

/-!
# $(1.001)^n$ の小数第 3000 位（東北大学 2026年度入試 後期 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Common/BinomialDigit/README.md)

正の実数 x を小数で表したときの小数第 k 位の数字は，x を 10ᵏ 倍した数の整数部分 ⌊x·10ᵏ⌋ の
一の位の数字，すなわち ⌊x·10ᵏ⌋ を 10 で割った余りである。
（(1.001)¹⁰⁰² = 1001¹⁰⁰²/10³⁰⁰⁶ は有限小数なので，小数での表し方は1通りに定まる。）
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Common.BinomialDigit

/-- (1) (1.001)¹⁰⁰⁰ > 2。 -/
theorem part1 : 2 < (1.001 : ℝ) ^ 1000 := by
  sorry

/-- (2) (1.001)¹⁰⁰² を小数で表したときの小数第 3000 位の数字（⌊(1.001)¹⁰⁰²·10³⁰⁰⁰⌋ を 10 で
割った余り）は 2。 -/
theorem part2 : ⌊(1.001 : ℝ) ^ 1002 * 10 ^ 3000⌋ % 10 = 2 := by
  sorry

end NyushiMath.Tohoku.Y2026.Common.BinomialDigit
