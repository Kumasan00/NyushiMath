module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateHumanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateHumanities.Problem03

/-- 4次方程式の左辺 x⁴ + ax³ + bx² + cx + d。 -/
def f (a b c d x : ℝ) : ℝ := x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d

/-- 条件 (i)：方程式 f(x) = 0 は 1 と -1 を解にもち，かつこれら以外の実数を解にもたない。 -/
def Cond1 (a b c d : ℝ) : Prop :=
  f a b c d 1 = 0 ∧ f a b c d (-1) = 0 ∧ ∀ x : ℝ, f a b c d x = 0 → x = 1 ∨ x = -1

/-- 条件 (ii)：a² + b² - c² = 2d + 2。 -/
def Cond2 (a b c d : ℝ) : Prop := a ^ 2 + b ^ 2 - c ^ 2 = 2 * d + 2

/-- 条件 (iii)：a² = 3(bc + cd + bd)。 -/
def Cond3 (a b c d : ℝ) : Prop := a ^ 2 = 3 * (b * c + c * d + b * d)

/-- 条件 (i)，(ii)，(iii) を同時に満たす組 (a, b, c, d) は (0, 0, 0, -1) だけである。 -/
theorem main :
    {t : ℝ × ℝ × ℝ × ℝ | Cond1 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ Cond2 t.1 t.2.1 t.2.2.1 t.2.2.2 ∧
        Cond3 t.1 t.2.1 t.2.2.1 t.2.2.2} =
      {(0, 0, 0, -1)} := by
  sorry

end NyushiMath.Tohoku.Y2026.LateHumanities.Problem03
