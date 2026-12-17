module

public import Mathlib

/-!
# さいころの持ち点が 4 の倍数となる確率（北海道大学 2026年度入試 理系 第5問 (1)・文系 第4問 (1)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Common/DiceScore/README.md)

さいころ 1 回の結果は `d : Fin 6` で表す（出た目は d + 1）。n 回試行した結果は
`ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目の結果）。6ⁿ 通りの列はどれも同様に確からしい。

理系 (1) が文系 (1)（試行回数 n = 3 の場合）と共通。理系 (2) は
`NyushiMath.Hokkaido.Y2026.Science.Problem05`，文系 (2) は
`NyushiMath.Hokkaido.Y2026.Humanities.Problem04` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Common.DiceScore

open Finset

/-- さいころの出た目（1 から 6 までの整数）。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 目 d が出たときに持ち点に掛ける数：3 の目なら 3，5 の目なら 5，3 と 5 以外の目なら 2。 -/
def mult (d : Fin 6) : ℕ := if face d = 3 then 3 else if face d = 5 then 5 else 2

/-- 出た目の列 l（先頭が 1 回目）のとおりに試行したあとの持ち点：最初の持ち点 1 に，各回の目に
応じた数を順に掛けたもの。 -/
def score (l : List (Fin 6)) : ℕ := l.foldl (fun s d ↦ s * mult d) 1

/-- 事象 E の確率：n 回試行した結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- 問題文の例：3 回試行して出た目が順番に 6，3，5 のとき，最後の持ち点は 30。 -/
theorem score_example : score [5, 2, 4] = 30 := by decide

/-- 理系 (1)・文系 (1)：n ≥ 2 のとき，n 回試行して最後の持ち点が 4 の倍数となる確率は
1 - (2n + 1)/3ⁿ。 -/
theorem part1 (n : ℕ) (hn : 2 ≤ n) :
    prob n (fun ω ↦ 4 ∣ score (List.ofFn ω)) = 1 - (2 * n + 1) / 3 ^ n := by
  sorry

end NyushiMath.Hokkaido.Y2026.Common.DiceScore
