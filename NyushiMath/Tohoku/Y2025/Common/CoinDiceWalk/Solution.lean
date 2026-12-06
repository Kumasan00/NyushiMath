module

public import Mathlib

/-!
# 硬貨とさいころによる数直線上の点の移動（東北大学 2025年度入試 理系・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Common/CoinDiceWalk/README.md)

試行 (∗) を n 回繰り返した結果は `ω : Fin n → Outcome` で表す（`ω i` は i + 1 回目の結果）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Common.CoinDiceWalk

open Finset

/-- 試行 (∗) の 1 回の結果：表（`heads`），または裏が出てさいころの目が d + 1（`tails d`）。 -/
inductive Outcome
  | heads
  | tails (d : Fin 6)
  deriving DecidableEq, Fintype

/-- 試行 (∗) の 1 回の結果の確率：表は 1/2，裏が出て目が d + 1 は 1/2 · 1/6。 -/
def weight : Outcome → ℚ
  | .heads => 1 / 2
  | .tails _ => 1 / 2 * (1 / 6)

/-- 試行 (∗) で点 P を進める量：表なら +1，裏でさいころの目 d + 1 が奇数なら +1，
偶数なら -2。 -/
def step : Outcome → ℤ
  | .heads => 1
  | .tails d => if Odd ((d : ℕ) + 1) then 1 else -2

/-- 原点を出発して，試行 (∗) を n 回繰り返した結果が ω のときの点 P の位置：各回に進める量の
和。 -/
def pos {n : ℕ} (ω : Fin n → Outcome) : ℤ := ∑ i, step (ω i)

/-- 試行 (∗) を n 回繰り返したときに点 P が原点にもどっている確率：n 回後の位置が 0 になる
結果の列 ω それぞれの確率（各回の確率の積）の和。 -/
def p (n : ℕ) : ℚ := ∑ ω : Fin n → Outcome with pos ω = 0, ∏ i, weight (ω i)

/-- (1) 試行 (∗) を 3 回繰り返したときに点 P が原点にもどっている確率は 27/64。 -/
theorem part1 : p 3 = 27 / 64 := by
  sorry

/-- (2) 試行 (∗) を 6 回繰り返したときに点 P が原点にもどっている確率は 1215/4096。 -/
theorem part2 : p 6 = 1215 / 4096 := by
  sorry

/-- (3) n が 3 で割り切れない正の整数のとき，試行 (∗) を n 回繰り返したときに点 P が原点に
もどっている確率は 0。 -/
theorem part3 (n : ℕ) (hn : 0 < n) (h3 : ¬3 ∣ n) : p n = 0 := by
  sorry

end NyushiMath.Tohoku.Y2025.Common.CoinDiceWalk
