module

public import Mathlib

/-!
# 北海道大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Humanities.Problem01

/-- 関数 f(x) = x³ - 6x² - 15x + 30。 -/
def f (x : ℝ) : ℝ := x ^ 3 - 6 * x ^ 2 - 15 * x + 30

/-- (1) f が極大値をとるのは x = -1 のときだけで極大値は 38，極小値をとるのは x = 5 のときだけで
極小値は -70。 -/
theorem part1 :
    {x | IsLocalMax f x} = {-1} ∧ {x | IsLocalMin f x} = {5} ∧ f (-1) = 38 ∧ f 5 = -70 := by
  sorry

/-- C: y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 l の条件：点 (-3, -6) を通り，C に接する（C のある点における接線である）。 -/
def IsTangentThrough (l : Set (ℝ × ℝ)) : Prop :=
  (∃ t, l = tangent t) ∧ ((-3, -6) : ℝ × ℝ) ∈ l

/-- (2) C 上の点 (-3, -6) を通り C に接する直線は，y = 48x + 138 と y = -(33/4)x - 123/4 の
2本である。 -/
theorem part2 (l : Set (ℝ × ℝ)) :
    IsTangentThrough l ↔
      l = {X | X.2 = 48 * X.1 + 138} ∨ l = {X | X.2 = -(33 / 4) * X.1 - 123 / 4} := by
  sorry

end NyushiMath.Hokkaido.Y2025.Humanities.Problem01
