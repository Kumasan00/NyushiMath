module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem04

open MeasureTheory

/-- 点 (|t| + |t - 2|, t³ - 12t)。 -/
def P (t : ℝ) : ℝ × ℝ := (|t| + |t - 2|, t ^ 3 - 12 * t)

/-- t が実数全体を動くとき点 P が描く曲線 C。 -/
def curve : Set (ℝ × ℝ) := Set.range P

/-- 曲線 C の囲む部分：C 上にない点のうち，C を横切らずに行ける範囲（C の補集合の連結成分）が
有界であるもの全体。 -/
def enclosed : Set (ℝ × ℝ) :=
  {p | p ∉ curve ∧ Bornology.IsBounded (connectedComponentIn curveᶜ p)}

/-- 曲線の囲む部分の面積は 64。 -/
theorem main : (volume enclosed).toReal = 64 := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem04
