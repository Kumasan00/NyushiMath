module

public import Mathlib

/-!
# 2026年度入試 理科 第5問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2026.Science.Problem05

/-- P(z) が単位円 C 上を動くときの Q(w)，w = (z - α)³ の軌跡 D。 -/
def D (α : ℂ) : Set ℂ := {w | ∃ z : ℂ, ‖z‖ = 1 ∧ w = (z - α) ^ 3}

/-- (1) α = -3 のとき，sin θ（θ は w の偏角）のとりうる値の範囲は [-23/27, 23/27]。 -/
theorem part1 (s : ℝ) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ Real.sin (Complex.arg ((z - (-3)) ^ 3)) = s) ↔
      s ∈ Set.Icc (-23 / 27) (23 / 27) := by
  sorry

/-- 条件：D は実軸の正の部分および負の部分の両方と共有点を持つ。 -/
def Cond (α : ℂ) : Prop :=
  (∃ w ∈ D α, w.im = 0 ∧ 0 < w.re) ∧ (∃ w ∈ D α, w.im = 0 ∧ w.re < 0)

/-- (2) R(α) が動きうる範囲の面積は 4√3。 -/
theorem part2 : (MeasureTheory.volume {α | Cond α}).toReal = 4 * Real.sqrt 3 := by
  sorry

end TodaiMath.Y2026.Science.Problem05
