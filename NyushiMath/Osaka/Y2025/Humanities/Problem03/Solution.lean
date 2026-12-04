module

public import Mathlib

/-!
# 大阪大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Humanities.Problem03

open MeasureTheory Set

/-- 放物線 C の式 y = x² - 1。 -/
def f (x : ℝ) : ℝ := x ^ 2 - 1

/-- 放物線 C: y = x² - 1。 -/
def C : Set (ℝ × ℝ) := {X | X.2 = f X.1}

/-- 点 P の条件：C 上にあり，y 軸上にない。 -/
def IsP (P : ℝ × ℝ) : Prop := P ∈ C ∧ P.1 ≠ 0

/-- C の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- C と線分 OP および y 軸で囲まれた図形：x 座標が 0 と P の x 座標の間にあり，x 座標が同じ
線分 OP 上の点と C 上の点の間（両端を含む）にある点全体。 -/
def regionS (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X | X.1 ∈ uIcc 0 P.1 ∧ ∃ Y ∈ segment ℝ 0 P, Y.1 = X.1 ∧ X.2 ∈ uIcc (f X.1) Y.2}

/-- C と P における接線 ℓ および y 軸で囲まれた図形：x 座標が 0 と P の x 座標の間にあり，
x 座標が同じ ℓ 上の点と C 上の点の間（両端を含む）にある点全体。 -/
def regionT (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X | X.1 ∈ uIcc 0 P.1 ∧ ∃ Y ∈ tangent P.1, Y.1 = X.1 ∧ X.2 ∈ uIcc (f X.1) Y.2}

/-- 面積 S。 -/
noncomputable def S (P : ℝ × ℝ) : ℝ := (volume (regionS P)).toReal

/-- 面積 T。 -/
noncomputable def T (P : ℝ × ℝ) : ℝ := (volume (regionT P)).toReal

/-- S - T の最大値は 1/3。 -/
theorem main : IsGreatest ((fun P ↦ S P - T P) '' {P | IsP P}) (1 / 3) := by
  sorry

end NyushiMath.Osaka.Y2025.Humanities.Problem03
