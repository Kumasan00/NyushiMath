module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 教育学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/Education/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.Education.Problem04

open MeasureTheory Real

/-- 曲線 C の式：y = (x³ - x + 2)e^(-x)。 -/
noncomputable def g (x : ℝ) : ℝ := (x ^ 3 - x + 2) * exp (-x)

/-- 曲線 C: y = (x³ - x + 2)e^(-x)。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = g p.1}

/-- f(k)：曲線 C と直線 y = k との共有点の個数。 -/
noncomputable def f (k : ℝ) : ℕ∞ := (C ∩ {p | p.2 = k}).encard

/-- (3) の対象：曲線 C，x 軸，y 軸，直線 x = α で囲まれる部分，すなわち 0 ≤ x ≤ α の範囲で C と x 軸
の間にある点全体（境界を含む）。 -/
def region (α : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.uIcc 0 (g p.1)}

/-- (1) k が実数全体を動くとき，f(k) の最大値は 4，最小値は 0。 -/
theorem part1 : IsGreatest (Set.range f) 4 ∧ IsLeast (Set.range f) 0 := by
  sorry

/-- (2) f(k) = 2 を満たす k の値の範囲は 0 < k < 2e^(-1) または 26e^(-3) < k < 2e。 -/
theorem part2 (k : ℝ) :
    f k = 2 ↔ k ∈ Set.Ioo 0 (2 * exp (-1)) ∪ Set.Ioo (26 * exp (-3)) (2 * exp 1) := by
  sorry

/-- (3) 囲まれる部分の面積は 7 - (α³ + 3α² + 5α + 7)e^(-α)。 -/
theorem part3 (α : ℝ) (hα : 0 < α) :
    (volume (region α)).toReal = 7 - (α ^ 3 + 3 * α ^ 2 + 5 * α + 7) * exp (-α) := by
  sorry

end NyushiMath.Waseda.Y2025.Education.Problem04
