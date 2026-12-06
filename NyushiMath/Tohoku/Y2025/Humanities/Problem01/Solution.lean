module

public import Mathlib
public import NyushiMath.Tohoku.Y2025.Common.CoinDiceWalk.Solution

/-!
# 東北大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Humanities/Problem01/README.md)

理系 第1問と共通。設定と証明は `NyushiMath.Tohoku.Y2025.Common.CoinDiceWalk` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Humanities.Problem01

open NyushiMath.Tohoku.Y2025.Common.CoinDiceWalk

/-- (1) 試行 (∗) を 3 回繰り返したときに点 P が原点にもどっている確率は 27/64。 -/
theorem part1 : p 3 = 27 / 64 :=
  Common.CoinDiceWalk.part1

/-- (2) 試行 (∗) を 6 回繰り返したときに点 P が原点にもどっている確率は 1215/4096。 -/
theorem part2 : p 6 = 1215 / 4096 :=
  Common.CoinDiceWalk.part2

/-- (3) n が 3 で割り切れない正の整数のとき，試行 (∗) を n 回繰り返したときに点 P が原点に
もどっている確率は 0。 -/
theorem part3 (n : ℕ) (hn : 0 < n) (h3 : ¬3 ∣ n) : p n = 0 :=
  Common.CoinDiceWalk.part3 n hn h3

end NyushiMath.Tohoku.Y2025.Humanities.Problem01
