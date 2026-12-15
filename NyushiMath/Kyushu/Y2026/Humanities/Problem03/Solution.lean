module

public import Mathlib

/-!
# 九州大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Humanities.Problem03

/-- (1) √2 は無理数である。 -/
theorem part1 : Irrational √2 := by
  sorry

/-- (2) 自然数 n について，(√2 + 1)ⁿ + (√2 - 1)ⁿ が整数となるための必要十分条件は n が偶数である
こと。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (∃ m : ℤ, (√2 + 1) ^ n + (√2 - 1) ^ n = m) ↔ Even n := by
  sorry

end NyushiMath.Kyushu.Y2026.Humanities.Problem03
