module

public import Mathlib

/-!
# 東京理科大学 2025年度入試 理学部第一部 学部共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/SciCommon/Problem03/README.md)

15 枚のコインは，問題文に並んでいる順に `Fin 15` で番号付けする（`i : Fin 15` は i + 1 番目のコイン）。
n 枚のコインを同時に取り出し投げた結果は，取り出したコインの組 `I : Finset (Fin 15)`（n 枚）と，そのうち
表が出たコインの組 `H ⊆ I`（残りの `I` のコインは裏が出た）の組 `(I, H)` で表す。取り出し方はどれも
同様に確からしく，どの取り出し方でも n 枚の表裏の出方 2ⁿ 通りは同様に確からしいので，結果 `(I, H)` は
どれも同様に確からしい。(-1, -1) のように表と裏の数が等しいコインでも，表と裏は区別する。
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.SciCommon.Problem03

open Finset

/-- 袋に入っている 15 枚のコインの (a, b)：表に書かれた数 a と裏に書かれた数 b の組。 -/
def coin : Fin 15 → ℤ × ℤ :=
  ![(-1, -1), (-1, 0), (-1, 1), (-1, 2), (-1, 3), (0, 0), (0, 1), (0, 2),
    (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

/-- 袋から n 枚のコインを同時に取り出し投げた結果 (I, H) の全体：I は取り出した n 枚のコインの組，
H は I のうち表が出たコインの組（どの結果も同様に確からしい）。 -/
def outcomes (n : ℕ) : Finset (Finset (Fin 15) × Finset (Fin 15)) :=
  {(I, H) | #I = n ∧ H ⊆ I}

/-- 結果 (I, H) で出た面に書かれた数の和 s：取り出したコインのうち，表が出たものは a，裏が出たものは b
を足す。 -/
def s (ω : Finset (Fin 15) × Finset (Fin 15)) : ℤ :=
  ∑ i ∈ ω.1, if i ∈ ω.2 then (coin i).1 else (coin i).2

/-- n 枚のコインを同時に取り出し投げるとき，s = k となる確率：同様に確からしい結果のうち，s = k である
ものの割合。 -/
def prob (n : ℕ) (k : ℤ) : ℚ := #{ω ∈ outcomes n | s ω = k} / #(outcomes n)

/-- (1) n = 2 のとき，s = 6 となる確率は 1/30。 -/
theorem part1 : prob 2 6 = 1 / 30 := by
  sorry

/-- (2) n = 2 のとき，s = 0 となる確率は 7/60。 -/
theorem part2 : prob 2 0 = 7 / 60 := by
  sorry

/-- (3) n = 3 のとき，s = -1 となる確率は 79/1820。 -/
theorem part3 : prob 3 (-1) = 79 / 1820 := by
  sorry

/-- (4) n = 3 のとき，s = 3 となる確率は 57/364。 -/
theorem part4 : prob 3 3 = 57 / 364 := by
  sorry

end NyushiMath.TUS.Y2025.SciCommon.Problem03
