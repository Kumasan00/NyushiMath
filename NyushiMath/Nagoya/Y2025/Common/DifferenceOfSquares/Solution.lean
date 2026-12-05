module

public import Mathlib

/-!
# 名古屋大学 2025年度入試 平方の差で表される整数（理系 第2問・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Common/DifferenceOfSquares/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Common.DifferenceOfSquares

/-- 条件 (∗)：a ≥ b ≥ 0 かつ a² - b² = c。 -/
def Cond (a b c : ℤ) : Prop := a ≥ b ∧ b ≥ 0 ∧ a ^ 2 - b ^ 2 = c

/-- (1) 条件 (∗) をみたす (a, b) は，c = 24 のとき (5, 1), (7, 5)，c = 25 のとき (5, 0), (13, 12)，
c = 26 のときなし。 -/
theorem part1 :
    {q : ℤ × ℤ | Cond q.1 q.2 24} = {(5, 1), (7, 5)} ∧
      {q : ℤ × ℤ | Cond q.1 q.2 25} = {(5, 0), (13, 12)} ∧
      {q : ℤ × ℤ | Cond q.1 q.2 26} = ∅ := by
  sorry

/-- (2) c = 4p^{2n} のとき，条件 (∗) をみたす (a, b) は (p^i + p^{2n-i}, p^{2n-i} - p^i)
（i = 0, 1, …, n）。 -/
theorem part2 (p n : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 0 < n) :
    {q : ℤ × ℤ | Cond q.1 q.2 (4 * (p : ℤ) ^ (2 * n))} =
      {q | ∃ i ≤ n,
        q = ((p : ℤ) ^ i + (p : ℤ) ^ (2 * n - i), (p : ℤ) ^ (2 * n - i) - (p : ℤ) ^ i)} := by
  sorry

end NyushiMath.Nagoya.Y2025.Common.DifferenceOfSquares
