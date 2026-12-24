module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 理工学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem03/README.md)

硬貨を k 回投げた結果を `ω : Fin k → Coin` で表す（`ω i` は i + 1 回目の結果）。
続けて投げる試行の結果は，はじめの n 回の結果と，続けて投げた回の結果の組で表す。
(1) は続けて投げる回数がいつも n 回なので，2²ⁿ 通りの組はどれも同様に確からしい。(2) は続けて投げる
回数 c + 1 がはじめの n 回の結果で変わり，組は同様に確からしくないので，それぞれの組の確率
（投げた回数だけ 1/2 をかけたもの）の和で確率を表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem03

open Finset Filter Topology

/-- 硬貨を1回投げた結果：表（`heads`）または裏（`tails`）。どちらの確率も 1/2。 -/
inductive Coin
  | heads
  | tails
  deriving DecidableEq, Fintype

/-- k 回投げた結果 ω のうちで，表が出た回数。 -/
def countHeads {k : ℕ} (ω : Fin k → Coin) : ℕ := #{i | ω i = .heads}

/-! ### (1) の設定 -/

/-- (1) の試行の結果：はじめの n 回の結果と，続けて投げた n 回の結果の組。 -/
abbrev Outcome₁ (n : ℕ) : Type := (Fin n → Coin) × (Fin n → Coin)

/-- はじめの n 回のうちで，表が出た回数 a。 -/
def a {n : ℕ} (ω : Outcome₁ n) : ℕ := countHeads ω.1

/-- 続けて投げた n 回のうちで，表が出た回数 b。 -/
def b {n : ℕ} (ω : Outcome₁ n) : ℕ := countHeads ω.2

/-- (1) の試行で事象 E の起こる確率：2ⁿ × 2ⁿ 通りの結果（どれも同様に確からしい）のうち E を満たす
ものの割合。 -/
def prob₁ (n : ℕ) (E : Outcome₁ n → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / (2 ^ n * 2 ^ n)

/-- 「a と b の和が n である」という事象の起こる場合の数 M_n。 -/
def M (n : ℕ) : ℕ := #{ω : Outcome₁ n | a ω + b ω = n}

/-! ### (2) の設定 -/

/-- (2) の試行の結果：はじめの n 回の結果 ω と，続けて投げた c + 1 回の結果の組（c は ω のうちで表が
出た回数）。 -/
abbrev Outcome₂ (n : ℕ) : Type := (ω : Fin n → Coin) × (Fin (countHeads ω + 1) → Coin)

/-- はじめの n 回のうちで，表が出た回数 c。 -/
def c {n : ℕ} (ω : Outcome₂ n) : ℕ := countHeads ω.1

/-- 続けて投げた c + 1 回のうちで，表が出た回数 d。 -/
def d {n : ℕ} (ω : Outcome₂ n) : ℕ := countHeads ω.2

/-- (2) の試行の結果が ω となる確率：投げた回数は全部で n + (c + 1) 回で，各回の結果の確率は 1/2 なので，
(1/2)^(n + (c + 1))。 -/
def weight {n : ℕ} (ω : Outcome₂ n) : ℚ := (1 / 2) ^ (n + (c ω + 1))

/-- (2) の試行で事象 E の起こる確率：E を満たす結果の確率の和。 -/
def prob₂ (n : ℕ) (E : Outcome₂ n → Prop) [DecidablePred E] : ℚ := ∑ ω with E ω, weight ω

/-- 「c = 0 である」という事象 C。 -/
abbrev C {n : ℕ} (ω : Outcome₂ n) : Prop := c ω = 0

/-- 「d = 0 である」という事象 D。 -/
abbrev D {n : ℕ} (ω : Outcome₂ n) : Prop := d ω = 0

/-! ### 主定理 -/

/-- (1) (シ) a と b の積が 0 である確率は (2ⁿ⁺¹ - 1)/4ⁿ，(ス) M₅ = 252，
(セ) n → ∞ のとき (1/n) log(n! M_n / nⁿ) → 2 log 2 - 1。 -/
theorem part1 :
    (∀ n : ℕ, 1 ≤ n → prob₁ n (fun ω ↦ a ω * b ω = 0) = (2 ^ (n + 1) - 1) / 4 ^ n) ∧
      M 5 = 252 ∧
      Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * Real.log (n.factorial * M n / (n : ℝ) ^ n)) atTop
        (𝓝 (2 * Real.log 2 - 1)) := by
  sorry

/-- (2) (ソ) n = 4 のとき，事象 D の起こる確率は 81/512，(タ) 一般の n に対して，事象 D が起こった
ときに事象 C の起こる条件付き確率（C と D がともに起こる確率を，D の起こる確率で割ったもの）は
(2/3)ⁿ。 -/
theorem part2 :
    prob₂ 4 D = 81 / 512 ∧
      ∀ n : ℕ, 1 ≤ n → prob₂ n (fun ω ↦ C ω ∧ D ω) / prob₂ n D = (2 / 3) ^ n := by
  sorry

end NyushiMath.Keio.Y2026.SciEng.Problem03
