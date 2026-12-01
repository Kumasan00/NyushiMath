module

public import Mathlib

/-!
# 京都大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem01

open MeasureTheory

/-- 円 C: x² + y² = 1。 -/
def C : Set (ℝ × ℝ) := {X | X.1 ^ 2 + X.2 ^ 2 = 1}

/-- 点 P の条件：C 上で，y 座標が t であり，第1象限にある。 -/
def IsP (t : ℝ) (P : ℝ × ℝ) : Prop := P ∈ C ∧ P.2 = t ∧ 0 < P.1 ∧ 0 < P.2

/-- 点 P における C の接線 l：P を通り半径 OP に垂直な直線 (X - P)·P = 0。 -/
def tangent (P : ℝ × ℝ) : Set (ℝ × ℝ) := {X | (X.1 - P.1) * P.1 + (X.2 - P.2) * P.2 = 0}

/-- 放物線 y = 2 - x²。 -/
def parabola (x : ℝ) : ℝ := 2 - x ^ 2

/-- 放物線と接線 l で囲まれる図形：l より上（l 上を含む）で放物線より下（放物線上を含む）にある
点全体。「l より上」は，真下（x 座標が同じ）に l 上の点があること。 -/
def region (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X | (∃ Y ∈ tangent P, Y.1 = X.1 ∧ Y.2 ≤ X.2) ∧ X.2 ≤ parabola X.1}

/-- 図形の面積 S。 -/
noncomputable def area (P : ℝ × ℝ) : ℝ := (volume (region P)).toReal

/-- S の最小値は √3/2。 -/
theorem main :
    IsLeast {S | ∃ t : ℝ, t ∈ Set.Ioo 0 1 ∧ ∃ P, IsP t P ∧ area P = S} (Real.sqrt 3 / 2) := by
  sorry

end NyushiMath.Kyoto.Y2026.Humanities.Problem01
