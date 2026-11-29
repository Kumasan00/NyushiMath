module

public import Mathlib

/-!
# 2025年度入試 文科 第1問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Humanities.Problem01

/-- 放物線 C: y = x² 上の点 (x, x²) が，点 (p, p²) における C の接線と直交し (p, p²) を通る直線上にある。
接線の傾きは 2p なので，この直線の傾きは -1/(2p)。 -/
def OnNormal (p x : ℝ) : Prop := x ^ 2 - p ^ 2 = -(x - p) / (2 * p)

/-- (1) Q の x 座標は -a - 1/(2a)。 -/
theorem part1 (a : ℝ) (ha : 0 < a) (x : ℝ) :
    x ≠ a ∧ OnNormal a x ↔ x = -a - 1 / (2 * a) := by
  sorry

/-- (2) R の x 座標の最小値は 5√2/4。 -/
theorem part2 :
    IsLeast {r | ∃ a > 0, ∃ q, (q ≠ a ∧ OnNormal a q) ∧ (r ≠ q ∧ OnNormal q r)}
      (5 * Real.sqrt 2 / 4) := by
  sorry

end TodaiMath.Y2025.Humanities.Problem01
