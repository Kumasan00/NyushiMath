module

public import Mathlib

/-!
# 大阪大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Science/Problem05/README.md)

文字列は文字のリスト `List Char` で表す（例：BAC は `['B', 'A', 'C']`）。コインの表を `true`，
裏を `false` とし，コインを n 回投げた結果を `s : Fin n → Bool`（`s i` は i + 1 回目の結果）で
表す。確率は 2^n 通りの結果の列のうち条件を満たすものの個数を 2^n で割ったもの。
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Science.Problem05

open Finset

/-- 操作：コインの結果 c が表（`true`）なら文字列の左から1文字目と2文字目を，
裏（`false`）なら2文字目と3文字目を入れかえる（3文字未満の文字列は使われない）。 -/
def op : List Char → Bool → List Char
  | a :: b :: l, true => b :: a :: l
  | a :: b :: c :: l, false => a :: c :: b :: l
  | l, _ => l

/-- 最初の文字列 ABC から，コインの出方 `coins` の順に操作を行ったあとの文字列。 -/
def after (coins : List Bool) : List Char := coins.foldl op ['A', 'B', 'C']

/-- コインを n 回続けて投げたあとの文字列が w である確率。 -/
def prob (n : ℕ) (w : List Char) : ℚ :=
  (#{s : Fin n → Bool | after (List.ofFn s) = w} : ℚ) / 2 ^ n

/-- p_n：コインを n 回続けて投げたあとの文字列が ABC である確率。 -/
def p (n : ℕ) : ℚ := prob n ['A', 'B', 'C']

/-- q_n：コインを n 回続けて投げたあとの文字列が BCA である確率。 -/
def q (n : ℕ) : ℚ := prob n ['B', 'C', 'A']

/-- (1) 正の整数 k に対し，p_{2k} - q_{2k} = (1/4)^k。 -/
theorem part1 (k : ℕ) (hk : 0 < k) : p (2 * k) - q (2 * k) = (1 / 4) ^ k := by
  sorry

/-- (2) 正の整数 n に対し，p_n は n が奇数なら 0，偶数なら 1/3 + (2/3)(1/2)^n。 -/
theorem part2 (n : ℕ) (hn : 0 < n) :
    (Odd n → p n = 0) ∧ (Even n → p n = 1 / 3 + 2 / 3 * (1 / 2) ^ n) := by
  sorry

end NyushiMath.Osaka.Y2025.Science.Problem05
