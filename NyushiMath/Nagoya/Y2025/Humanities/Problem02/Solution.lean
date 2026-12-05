module

public import Mathlib
public import NyushiMath.Nagoya.Y2025.Common.DifferenceOfSquares.Solution

/-!
# 名古屋大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Humanities/Problem02/README.md)

理系 第2問と共通。設定と証明は `NyushiMath.Nagoya.Y2025.Common.DifferenceOfSquares` にある。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Humanities.Problem02

open NyushiMath.Nagoya.Y2025.Common.DifferenceOfSquares

/-- (1) 条件 (∗) をみたす (a, b) は，c = 24 のとき (5, 1), (7, 5)，c = 25 のとき (5, 0), (13, 12)，
c = 26 のときなし。 -/
theorem part1 :
    {q : ℤ × ℤ | Cond q.1 q.2 24} = {(5, 1), (7, 5)} ∧
      {q : ℤ × ℤ | Cond q.1 q.2 25} = {(5, 0), (13, 12)} ∧
      {q : ℤ × ℤ | Cond q.1 q.2 26} = ∅ :=
  Common.DifferenceOfSquares.part1

/-- (2) c = 4p^{2n} のとき，条件 (∗) をみたす (a, b) は (p^i + p^{2n-i}, p^{2n-i} - p^i)
（i = 0, 1, …, n）。 -/
theorem part2 (p n : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 0 < n) :
    {q : ℤ × ℤ | Cond q.1 q.2 (4 * (p : ℤ) ^ (2 * n))} =
      {q | ∃ i ≤ n,
        q = ((p : ℤ) ^ i + (p : ℤ) ^ (2 * n - i), (p : ℤ) ^ (2 * n - i) - (p : ℤ) ^ i)} :=
  Common.DifferenceOfSquares.part2 p n hp hp3 hn

end NyushiMath.Nagoya.Y2025.Humanities.Problem02
