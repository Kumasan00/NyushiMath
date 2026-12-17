module

public import Mathlib

/-!
# 北海道大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.LateScience.Problem03

open Set

/-- 直線 ℓ：(1 + 7a)x + (7 - a)y + 5a - 5 = 0。 -/
def ℓ (a : ℝ) : Set (ℝ × ℝ) := {p | (1 + 7 * a) * p.1 + (7 - a) * p.2 + 5 * a - 5 = 0}

/-- (1) a の値によらず ℓ が通る点はただ1つで，A(-3/5, 4/5)。 -/
theorem part1 : {p : ℝ × ℝ | ∀ a : ℝ, p ∈ ℓ a} = {(-3 / 5, 4 / 5)} := by
  sorry

/-- (2) の対象：a が a > 0 の範囲で変化するとき，直線 ℓ が通過する領域 D。 -/
def D : Set (ℝ × ℝ) := ⋃ a ∈ Ioi (0 : ℝ), ℓ a

/-- (2) D は，2直線 y = 7x + 5，y = (5 - x)/7 の両方より上の部分と両方より下の部分（境界を
含まない）に，2直線の交点 A(-3/5, 4/5) を加えたもの。 -/
theorem part2 :
    D = {p | 7 * p.1 + 5 < p.2 ∧ (5 - p.1) / 7 < p.2} ∪
      {p | p.2 < 7 * p.1 + 5 ∧ p.2 < (5 - p.1) / 7} ∪ {(-3 / 5, 4 / 5)} := by
  sorry

end NyushiMath.Hokkaido.Y2026.LateScience.Problem03
