module

public import Mathlib

/-!
# 一橋大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem01

/-- 条件：|x² - 7x + 1| = y² かつ y > 0。 -/
def Condition (x y : ℤ) : Prop := |x ^ 2 - 7 * x + 1| = y ^ 2 ∧ y > 0

/-- 条件を満たす整数の組 (x, y) は (-8, 11), (-1, 3), (0, 1), (2, 3), (5, 3), (7, 1), (8, 3),
(15, 11) の8組。 -/
theorem main :
    {p : ℤ × ℤ | Condition p.1 p.2} =
      {(-8, 11), (-1, 3), (0, 1), (2, 3), (5, 3), (7, 1), (8, 3), (15, 11)} := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem01
