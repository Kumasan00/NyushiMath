module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem03/README.md)

k 回の取り出しの結果は `ω : Fin k → Fin 10` で表す（`ω i` は i + 1 回目に取り出したボール）。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem03

open Finset

/-- ボール `b : Fin 10` に付けられた番号（1 番から 10 番まで）：b + 1。 -/
def num (b : Fin 10) : ℕ := b + 1

/-- P_n：k 回の取り出し方 ω（10ᵏ 通り，どれも同様に確からしい）のうち，取り出したボールに
1 番から 6 番までの番号が 1 回も含まれず，7 番の番号がちょうど n 回含まれるものの割合。 -/
def P (k n : ℕ) : ℚ :=
  #{ω : Fin k → Fin 10 | (∀ i, num (ω i) ∉ Icc 1 6) ∧ #{i | num (ω i) = 7} = n} / 10 ^ k

/-- (2)(3) の対象：k > n の範囲で P_n が最大となる n の集合。 -/
def maxIndices (k : ℕ) : Set ℕ := {n | n < k ∧ ∀ m, m < k → P k m ≤ P k n}

/-- (2)(3) の前提：k が正の整数のとき，k > n の範囲で P_n が最大となる n は存在する。 -/
theorem maxIndices_nonempty {k : ℕ} (hk : 0 < k) : (maxIndices k).Nonempty := by
  sorry

/-- (1) P_n = ₖCₙ 3ᵏ⁻ⁿ / 10ᵏ。 -/
theorem part1 (k n : ℕ) (hn : n < k) : P k n = k.choose n * 3 ^ (k - n) / 10 ^ k := by
  sorry

/-- (2) k = 100 のとき，P_n が最大となる n は 25 だけである。 -/
theorem part2 : maxIndices 100 = {25} := by
  sorry

/-- (3) P_n が最大となる n がちょうど 2 つ存在するのは，k を 4 で割った余りが 3 のときである。 -/
theorem part3 (k : ℕ) : (maxIndices k).ncard = 2 ↔ k % 4 = 3 := by
  sorry

end NyushiMath.Kyushu.Y2025.LateScience.Problem03
