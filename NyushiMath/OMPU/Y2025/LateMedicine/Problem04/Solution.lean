module

public import Mathlib

/-!
# 大阪医科薬科大学 2025年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/LateMedicine/Problem04/README.md)

番号札を取り出してもとに戻す試行を 3 回繰り返した結果を `ω : Fin 3 → Fin 10` で表す（`ω 0`，`ω 1`，
`ω 2` が順に 1，2，3 回目の結果で，記録した数字は `ω i + 1`）。10³ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.LateMedicine.Problem04

open Finset

/-- 番号札に書かれた数字：`d : Fin 10` は数字 d + 1 の番号札を表す（数字は 1 から 10 まで）。 -/
def num (d : Fin 10) : ℕ := (d : ℕ) + 1

/-- 記録した 3 つの数字の最大値 X。 -/
def X (ω : Fin 3 → Fin 10) : ℕ := max (num (ω 0)) (max (num (ω 1)) (num (ω 2)))

/-- 記録した 3 つの数字の最小値 Y。 -/
def Y (ω : Fin 3 → Fin 10) : ℕ := min (num (ω 0)) (min (num (ω 1)) (num (ω 2)))

/-- 事象 E の確率：試行を 3 回繰り返した結果の 10³ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 10) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 10 ^ 3

/-- (3) の対象：X ≧ 8 のとき，Y ≦ 2 である条件付き確率。 -/
def condProb : ℚ := prob (fun ω ↦ 8 ≤ X ω ∧ Y ω ≤ 2) / prob (fun ω ↦ 8 ≤ X ω)

/-- (1) X > Y である確率は 99/100。 -/
theorem part1 : prob (fun ω ↦ Y ω < X ω) = 99 / 100 := by
  sorry

/-- (2) X ≦ Y + 2 である確率は 4/25。 -/
theorem part2 : prob (fun ω ↦ X ω ≤ Y ω + 2) = 4 / 25 := by
  sorry

/-- (3) X ≧ 8 のとき，Y ≦ 2 である条件付き確率は 30/73。 -/
theorem part3 : condProb = 30 / 73 := by
  sorry

end NyushiMath.OMPU.Y2025.LateMedicine.Problem04
