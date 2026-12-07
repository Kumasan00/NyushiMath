module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem05/README.md)

試行を n 回繰り返した結果は `ω : Fin n → Outcome` で表す（`ω i` は i + 1 回目の結果）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem05

open Finset

/-- 大小 2 個のさいころを同時に 1 回投げた結果：`(i, j)` は大きいさいころの目 X が i + 1，
小さいさいころの目 Y が j + 1。 -/
abbrev Outcome := Fin 6 × Fin 6

/-- 大きいさいころの出た目 X（1 から 6 までの整数）。 -/
def X (o : Outcome) : ℕ := (o.1 : ℕ) + 1

/-- 小さいさいころの出た目 Y（1 から 6 までの整数）。 -/
def Y (o : Outcome) : ℕ := (o.2 : ℕ) + 1

/-- 点 A の 1 回の移動：X が 2, 4, 6 のとき +1，それ以外（X は 1 から 6 までなので 1, 3, 5）の
とき -1。 -/
def stepA (o : Outcome) : ℤ := if X o ∈ ({2, 4, 6} : Finset ℕ) then 1 else -1

/-- 点 B の 1 回の移動：X が 3, 6 のとき +1，それ以外（1, 2, 4, 5）のとき -1。 -/
def stepB (o : Outcome) : ℤ := if X o ∈ ({3, 6} : Finset ℕ) then 1 else -1

/-- 点 C の 1 回の移動：Y が 1, 3, 5 のとき +1，それ以外（2, 4, 6）のとき -1。 -/
def stepC (o : Outcome) : ℤ := if Y o ∈ ({1, 3, 5} : Finset ℕ) then 1 else -1

/-- aₙ：原点を出発して，試行を n 回繰り返した結果が ω のときの点 A の座標（各回の移動の和）。 -/
def a {n : ℕ} (ω : Fin n → Outcome) : ℤ := ∑ i, stepA (ω i)

/-- bₙ：原点を出発して，試行を n 回繰り返した結果が ω のときの点 B の座標（各回の移動の和）。 -/
def b {n : ℕ} (ω : Fin n → Outcome) : ℤ := ∑ i, stepB (ω i)

/-- cₙ：原点を出発して，試行を n 回繰り返した結果が ω のときの点 C の座標（各回の移動の和）。 -/
def c {n : ℕ} (ω : Fin n → Outcome) : ℤ := ∑ i, stepC (ω i)

/-- 事象 E の確率：試行を n 回繰り返した結果の 36ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Outcome) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 36 ^ n

/-- p：aₙ = bₙ = n - 2 となる確率。 -/
def p (n : ℕ) : ℚ := prob n fun ω ↦ a ω = n - 2 ∧ b ω = n - 2

/-- q：aₙ = cₙ = n - 2 となる確率。 -/
def q (n : ℕ) : ℚ := prob n fun ω ↦ a ω = n - 2 ∧ c ω = n - 2

/-- 問題文の例：1 回目の試行で X = 2，Y = 3 だとすると，a₁ = 1，b₁ = -1，c₁ = 1。 -/
theorem example_one : a (fun _ : Fin 1 ↦ ((1, 2) : Outcome)) = 1 ∧
    b (fun _ : Fin 1 ↦ ((1, 2) : Outcome)) = -1 ∧ c (fun _ : Fin 1 ↦ ((1, 2) : Outcome)) = 1 := by
  decide

/-- (1) a₂ = b₂ となる確率は 13/36，a₂ = b₂ = c₂ となる確率は 7/48。 -/
theorem part1 :
    prob 2 (fun ω ↦ a ω = b ω) = 13 / 36 ∧ prob 2 (fun ω ↦ a ω = b ω ∧ b ω = c ω) = 7 / 48 := by
  sorry

/-- (2) aₙ = n - 2 となる確率も cₙ = n - 2 となる確率も n/2ⁿ。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    prob n (fun ω ↦ a ω = n - 2) = n / 2 ^ n ∧ prob n (fun ω ↦ c ω = n - 2) = n / 2 ^ n := by
  sorry

/-- (3) p/q = 2(2/3)ⁿ。 -/
theorem part3 (n : ℕ) (hn : 0 < n) : p n / q n = 2 * (2 / 3) ^ n := by
  sorry

end NyushiMath.Tohoku.Y2026.LateScience.Problem05
