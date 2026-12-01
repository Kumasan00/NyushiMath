module

public import Mathlib

/-!
# 3枚の札の最大番号の期待値（京都大学 2026年度入試 理系 第6問・文系 第5問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Common/MaxCardExpectation/README.md)

札は番号で表し，3枚を同時に取り出す取り出し方は {1, …, n} の3元部分集合で表す。
各取り出し方は同様に確からしいので，X の期待値はすべての取り出し方にわたる X の平均である。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation

/-- 袋の中の札：1 から n までの番号が書かれた n 枚の札（同じ番号の札はない）。 -/
def cards (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- 3枚の札を同時に取り出す取り出し方：札の3元部分集合（どれも同様に確からしい）。 -/
def draws (n : ℕ) : Finset (Finset ℕ) := (cards n).powersetCard 3

/-- 取り出した札 s のうち一番大きな番号 X。 -/
def X (s : Finset ℕ) : ℕ := s.sup id

/-- X の期待値：同様に確からしい取り出し方すべてにわたる X の平均。 -/
def expectation (n : ℕ) : ℚ := (∑ s ∈ draws n, (X s : ℚ)) / ((draws n).card : ℚ)

/-- X の期待値は 3(n + 1)/4 である。 -/
theorem main (n : ℕ) (hn : 3 ≤ n) : expectation n = 3 * ((n : ℚ) + 1) / 4 := by
  sorry

end NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation
