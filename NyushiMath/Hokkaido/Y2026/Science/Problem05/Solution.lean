module

public import Mathlib
public import NyushiMath.Hokkaido.Y2026.Common.DiceScore.Solution

/-!
# 北海道大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem05/README.md)

文系 第4問 (1) は (1) で試行回数を n = 3 とした場合。(2) は理系のみの設問。
設定と共通部分の証明は `NyushiMath.Hokkaido.Y2026.Common.DiceScore` にある。

(2) では，ちょうど k 回目で試行を終了する確率を，k 回の目の列 `ω : Fin k → Fin 6`（6ᵏ 通り，
同様に確からしい）で数える。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem05

open NyushiMath.Hokkaido.Y2026.Common.DiceScore

/-- (1) n ≥ 2 のとき，n 回試行して最後の持ち点が 4 の倍数となる確率は 1 - (2n + 1)/3ⁿ。 -/
theorem part1 (n : ℕ) (hn : 2 ≤ n) :
    prob n (fun ω ↦ 4 ∣ score (List.ofFn ω)) = 1 - (2 * n + 1) / 3 ^ n :=
  Common.DiceScore.part1 n hn

/-- 出た目の列 l（先頭が 1 回目）の最後の回で試行を終了する：l のとおりに試行したあとの持ち点が
はじめて 15 以上となる。すなわち，最後の回のあとの持ち点は 15 以上で，それより前の各時点
（最初の j 回（j < l の長さ）のあと）の持ち点は 15 未満。 -/
def EndsAtLast (l : List (Fin 6)) : Prop :=
  15 ≤ score l ∧ ∀ j < l.length, score (l.take j) < 15

instance : DecidablePred EndsAtLast := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- ちょうど k 回目で試行を終了する確率：k 回の目の列 ω のうち，k 回目で終了するものの割合。 -/
def probEnd (k : ℕ) : ℚ := prob k fun ω ↦ EndsAtLast (List.ofFn ω)

/-- 試行は確率 1 で終了する：ちょうど k 回目で終了する確率の，k = 0, 1, 2, … についての和は 1。 -/
theorem hasSum_probEnd : HasSum (fun k ↦ (probEnd k : ℝ)) 1 := by
  sorry

/-- (2) 終了するまでに試行した回数の期待値（ちょうど k 回目で終了する確率を重みとする k の和）は
371/108。 -/
theorem part2 : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd k) (371 / 108) := by
  sorry

end NyushiMath.Hokkaido.Y2026.Science.Problem05
