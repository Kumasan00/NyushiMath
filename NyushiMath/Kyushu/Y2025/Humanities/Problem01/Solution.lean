module

public import Mathlib

/-!
# 九州大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Humanities.Problem01

/-- 曲線 y = x³ + x² - x - 1 の式。 -/
def f (x : ℝ) : ℝ := x ^ 3 + x ^ 2 - x - 1

/-- 曲線 y = x² の式。 -/
def g (x : ℝ) : ℝ := x ^ 2

/-- 曲線 y = h(x) の x = t における接線：点 (t, h(t)) を通り，傾きが微分係数 h'(t) の直線。 -/
noncomputable def tangent (h : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv h t * (X.1 - t) + h t}

/-- 直線 l の条件：2曲線 y = x³ + x² - x - 1，y = x² の両方に接する。 -/
def IsCommonTangent (l : Set (ℝ × ℝ)) : Prop :=
  (∃ a, l = tangent f a) ∧ ∃ b, l = tangent g b

/-- 2つの曲線の両方に接する直線は，y = 0 と y = 4x - 4 の2本である。 -/
theorem main (l : Set (ℝ × ℝ)) :
    IsCommonTangent l ↔ l = {X | X.2 = 0} ∨ l = {X | X.2 = 4 * X.1 - 4} := by
  sorry

end NyushiMath.Kyushu.Y2025.Humanities.Problem01
