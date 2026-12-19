module

public import Mathlib

/-!
# 神戸大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem04/README.md)

数字 c が書かれたカードを `c : Fin 5` で表す。n 回の試行で取り出したカードの列を
`ω : Fin n → Fin 5` で表す（`ω k` は k + 1 回目に取り出したカードの数字 a_{k+1}）。
取り出したカードはもとに戻すので，5ⁿ 通りの列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem04

open Finset

/-- S_n = a_1 + a_2 + ⋯ + a_n：取り出したカードの列 ω に書かれた数字の和。 -/
def S {n : ℕ} (ω : Fin n → Fin 5) : ℕ := ∑ k, (ω k : ℕ)

/-- 事象 E の確率：n 回の試行で取り出したカードの 5ⁿ 通りの列 ω（どれも同様に確からしい）の
うち E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 5) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 5 ^ n

/-- x_n：S_n を 3 で割った余りが 0 となる確率。 -/
def x (n : ℕ) : ℚ := prob n fun ω ↦ S ω % 3 = 0

/-- y_n：S_n を 3 で割った余りが 1 となる確率。 -/
def y (n : ℕ) : ℚ := prob n fun ω ↦ S ω % 3 = 1

/-- z_n：S_n を 3 で割った余りが 2 となる確率。 -/
def z (n : ℕ) : ℚ := prob n fun ω ↦ S ω % 3 = 2

/-- 数列 {b_n}：b_n = x_{3n}（n = 1, 2, 3, …）。 -/
def b (n : ℕ) : ℚ := x (3 * n)

/-- (1) x_{n+1} = (2 - y_n)/5，y_{n+1} = (1 + x_n + y_n)/5，z_{n+1} = (2 - x_n)/5。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    x (n + 1) = (2 - y n) / 5 ∧ y (n + 1) = (1 + x n + y n) / 5 ∧
      z (n + 1) = (2 - x n) / 5 := by
  sorry

/-- (2) x_{n+3} = (42 - x_n)/125。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : x (n + 3) = (42 - x n) / 125 := by
  sorry

/-- (3) 数列 {b_n} の一般項は b_n = 1/3 + (2/3)(-1/125)ⁿ。 -/
theorem part3 (n : ℕ) (hn : 1 ≤ n) : b n = 1 / 3 + 2 / 3 * (-1 / 125) ^ n := by
  sorry

end NyushiMath.Kobe.Y2025.LateScience.Problem04
