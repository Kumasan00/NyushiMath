module

public import Mathlib
public import NyushiMath.Hokkaido.Y2026.Common.DiceScore.Solution

/-!
# 北海道大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Humanities/Problem04/README.md)

(1) は理系 第5問 (1) で試行回数を n = 3 とした場合。(2) は文系のみの設問。
設定と共通部分の証明は `NyushiMath.Hokkaido.Y2026.Common.DiceScore` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Humanities.Problem04

open NyushiMath.Hokkaido.Y2026.Common.DiceScore

/-- (1) 3 回試行したとき，最後の持ち点が 4 の倍数となる確率は 20/27。 -/
theorem part1 : prob 3 (fun ω ↦ 4 ∣ score (List.ofFn ω)) = 20 / 27 := by
  rw [Common.DiceScore.part1 3 (by norm_num)]
  norm_num

/-- (2) 4 回試行したとき，最後の持ち点が平方数（ある自然数の 2 乗）となる確率は 19/54。 -/
theorem part2 : prob 4 (fun ω ↦ IsSquare (score (List.ofFn ω))) = 19 / 54 := by
  sorry

end NyushiMath.Hokkaido.Y2026.Humanities.Problem04
