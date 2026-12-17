module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem01

open Finset Nat

/-- (1) 15120 の正の約数の個数は 80，正の約数の総和は 59520。 -/
theorem part1 : #(Nat.divisors 15120) = 80 ∧ ∑ d ∈ Nat.divisors 15120, d = 59520 := by
  sorry

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 事象 E の確率：さいころを n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- (2) さいころを 3 回投げて出た目を順に k，m，n とするとき，k + m が n で割り切れる確率は
11/27。 -/
theorem part2 : prob 3 (fun ω ↦ face (ω 2) ∣ face (ω 0) + face (ω 1)) = 11 / 27 := by
  sorry

/-- (3) ⁶√(6!) < 3 < log₆(6!) で，log₆(6!) のほうが大きく，3 はその間にある整数。 -/
theorem part3 : (6 ! : ℝ) ^ ((1 : ℝ) / 6) < 3 ∧ 3 < Real.logb 6 (6 !) := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem01
