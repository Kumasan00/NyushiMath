module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 経済学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem03/README.md)

硬貨を 3 回投げた結果を `ω : Fin 3 → Coin` で表す。`ω 0`，`ω 1`，`ω 2` がそれぞれ規則 A₂，A₃，A₄ で
投げた結果。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem03

open Finset

/-- 硬貨を 1 回投げた結果：表（`heads`）または裏（`tails`）。 -/
inductive Coin
  | heads
  | tails
  deriving DecidableEq, Fintype

/-- 硬貨を 1 回投げたとき，表が出る確率は 1/3，裏が出る確率は 2/3。 -/
def coinProb : Coin → ℚ
  | .heads => 1 / 3
  | .tails => 2 / 3

/-- 規則 Aₙ（n = 2, 3, 4）：aₙ₋₁ = a のとき，硬貨を 1 回投げて表が出て a ≦ 2 ならば aₙ = 2a，
それ以外ならば aₙ = a。 -/
def rule (a : ℕ) (c : Coin) : ℕ := if c = .heads ∧ a ≤ 2 then 2 * a else a

/-- 規則 A₁：a₁ = 1。 -/
def a₁ (_ω : Fin 3 → Coin) : ℕ := 1

/-- 規則 A₂ で定まる a₂。 -/
def a₂ (ω : Fin 3 → Coin) : ℕ := rule (a₁ ω) (ω 0)

/-- 規則 A₃ で定まる a₃。 -/
def a₃ (ω : Fin 3 → Coin) : ℕ := rule (a₂ ω) (ω 1)

/-- 規則 A₄ で定まる a₄。 -/
def a₄ (ω : Fin 3 → Coin) : ℕ := rule (a₃ ω) (ω 2)

/-- X = 10³a₁ + 10²a₂ + 10a₃ + a₄。 -/
def X (ω : Fin 3 → Coin) : ℕ := 10 ^ 3 * a₁ ω + 10 ^ 2 * a₂ ω + 10 * a₃ ω + a₄ ω

/-- X の一の位の自然数 Y。 -/
def Y (ω : Fin 3 → Coin) : ℕ := X ω % 10

/-- 硬貨を 3 回投げた結果が ω となる確率：各回の結果の確率の積（各回の結果は独立）。 -/
def weight (ω : Fin 3 → Coin) : ℚ := ∏ i, coinProb (ω i)

/-- 事象 E の確率：E を満たす結果 ω の確率の和。 -/
def prob (E : (Fin 3 → Coin) → Prop) [DecidablePred E] : ℚ := ∑ ω with E ω, weight ω

/-- 事象 F が起こったときの事象 E の条件付き確率 P(E ∩ F)/P(F)。 -/
def condProb (E F : (Fin 3 → Coin) → Prop) [DecidablePred E] [DecidablePred F] : ℚ :=
  prob (fun ω ↦ E ω ∧ F ω) / prob F

/-- 結果 ω で定まる値 f の期待値：（値）×（その結果の確率）の和。 -/
def expectation (f : (Fin 3 → Coin) → ℚ) : ℚ := ∑ ω, f ω * weight ω

/-- (1) (43)/(44) a₃ = 2 である確率は 4/9，(45)/(46)(47) a₄ = 4 である確率は 7/27。 -/
theorem part1 : prob (fun ω ↦ a₃ ω = 2) = 4 / 9 ∧ prob (fun ω ↦ a₄ ω = 4) = 7 / 27 := by
  sorry

/-- (2) (48) X の取りうる値は 7 通り。 -/
theorem part2 : (Set.range X).encard = 7 := by
  sorry

/-- (3) (49)/(50) X が 3 の倍数である確率は 2/9，(51)/(52) X が 3 の倍数であるとき，4 の倍数でない
条件付き確率は 2/3。 -/
theorem part3 : prob (fun ω ↦ 3 ∣ X ω) = 2 / 9 ∧
    condProb (fun ω ↦ ¬4 ∣ X ω) (fun ω ↦ 3 ∣ X ω) = 2 / 3 := by
  sorry

/-- (4) (53)(54)/(55) Y の期待値は 20/9，(56)(57)(58)(59)/(60) X の期待値は 3460/3。 -/
theorem part4 : expectation (fun ω ↦ Y ω) = 20 / 9 ∧ expectation (fun ω ↦ X ω) = 3460 / 3 := by
  sorry

end NyushiMath.Keio.Y2026.Economics.Problem03
