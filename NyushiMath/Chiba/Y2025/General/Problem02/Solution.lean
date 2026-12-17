module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem02

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 事象 E の確率：さいころを n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- 出る目の総和。 -/
def total {n : ℕ} (ω : Fin n → Fin 6) : ℕ := ∑ i, face (ω i)

/-- (1) 1 個のさいころを 4 回投げるとき，出る目の総和が 21 以上になる確率は 35/1296。 -/
theorem part1 : prob 4 (fun ω ↦ 21 ≤ total ω) = 35 / 1296 := by
  sorry

/-- (2) 1 個のさいころを 5 回投げるとき，出る目の総和が 10 以上になる確率は 425/432。 -/
theorem part2 : prob 5 (fun ω ↦ 10 ≤ total ω) = 425 / 432 := by
  sorry


end NyushiMath.Chiba.Y2025.General.Problem02
