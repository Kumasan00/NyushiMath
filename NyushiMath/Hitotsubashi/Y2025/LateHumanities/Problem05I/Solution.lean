module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第5問 [I]

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem05I/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem05I

/-- 図形 C：x² + y² - 1 - t(4x + 2y - 10) = 0 で表される点全体。 -/
def C (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 - 1 - t * (4 * p.1 + 2 * p.2 - 10) = 0}

/-- 条件：C が半径 1 以上 4 以下の円となる（ある中心 (a, b) と 1 ≤ r ≤ 4 について，
C が中心 (a, b)，半径 r の円に一致する）。 -/
def Admissible (t : ℝ) : Prop :=
  ∃ a b r : ℝ, 1 ≤ r ∧ r ≤ 4 ∧ C t = {p | (p.1 - a) ^ 2 + (p.2 - b) ^ 2 = r ^ 2}

/-- 問いの対象：条件を満たすように t が動くとき，C が通過してできる領域。 -/
def region : Set (ℝ × ℝ) := ⋃ (t : ℝ) (_ : Admissible t), C t

/-- 通過領域は，円 (x + 2)² + (y + 1)² = 16 の周および内部から円 x² + y² = 1 の内部を除いた部分と，
円 (x - 6)² + (y - 3)² = 16 の周および内部から円 (x - 4)² + (y - 2)² = 1 の内部を除いた部分を
合わせたもの。 -/
theorem main :
    region =
      {p | (p.1 + 2) ^ 2 + (p.2 + 1) ^ 2 ≤ 16 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2} ∪
        {p | (p.1 - 6) ^ 2 + (p.2 - 3) ^ 2 ≤ 16 ∧ 1 ≤ (p.1 - 4) ^ 2 + (p.2 - 2) ^ 2} := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem05I
