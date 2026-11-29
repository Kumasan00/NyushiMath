module

public import Mathlib

/-!
# 2025年度入試 文科 第4問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Humanities.Problem04

/-- 連立不等式 y ≤ -x²/2 + 2, y ≥ |x² + a|, -1 ≤ x ≤ 1 の表す領域。 -/
def region (a : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ≤ -p.1 ^ 2 / 2 + 2 ∧ |p.1 ^ 2 + a| ≤ p.2 ∧ -1 ≤ p.1 ∧ p.1 ≤ 1}

/-- 領域の面積 S(a)。 -/
noncomputable def S (a : ℝ) : ℝ := (MeasureTheory.volume (region a)).toReal

/-- -2 ≤ a < 2 における S(a) の最大値は 19/6（a = -1/4 のとき）。 -/
theorem main : IsGreatest (S '' Set.Ico (-2) 2) (19 / 6) := by
  sorry

end TodaiMath.Y2025.Humanities.Problem04
