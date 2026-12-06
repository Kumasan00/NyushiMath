module

public import Mathlib

/-!
# 東北大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateScience/Problem03/README.md)

xy 平面の点と ab 平面の点 (a, b) をどちらも `ℝ × ℝ` の点と同一視する。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateScience.Problem03

/-- 放物線 y = (x - a)² - b。 -/
def parabola (a b : ℝ) : Set (ℝ × ℝ) := {X | X.2 = (X.1 - a) ^ 2 - b}

/-- 求める対象：0 ≤ a ≤ 1 を満たし，放物線 y = (x - a)² - b が線分 OP（O(0, 0)，P(1, 1)）
および線分 AB（A(-1, 0)，B(0, 1)）の両方と共有点をもつような (a, b) 全体の集合 E。 -/
def E : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ (parabola p.1 p.2 ∩ segment ℝ (0, 0) (1, 1)).Nonempty ∧
    (parabola p.1 p.2 ∩ segment ℝ (-1, 0) (0, 1)).Nonempty}

/-- E は，0 ≤ a ≤ 1/2 で -a - 1/4 ≤ b ≤ a² の部分と，1/2 ≤ a ≤ 1 で a² - 1 ≤ b ≤ a² の部分の
和集合（境界を含む）である。 -/
theorem main :
    E = {p | p.1 ∈ Set.Icc 0 (1 / 2) ∧ p.2 ∈ Set.Icc (-p.1 - 1 / 4) (p.1 ^ 2)} ∪
      {p | p.1 ∈ Set.Icc (1 / 2) 1 ∧ p.2 ∈ Set.Icc (p.1 ^ 2 - 1) (p.1 ^ 2)} := by
  sorry

end NyushiMath.Tohoku.Y2025.LateScience.Problem03
