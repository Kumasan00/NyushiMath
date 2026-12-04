module

public import Mathlib

/-!
# 大阪大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Science.Problem02

/-- 関数 f(x) = x³ + 3px² + 3mx。 -/
def f (p m x : ℝ) : ℝ := x ^ 3 + 3 * p * x ^ 2 + 3 * m * x

/-- 条件：f は x = α で極大値をとり，x = β で極小値をとる。 -/
def Cond (p m α β : ℝ) : Prop := IsLocalMax (f p m) α ∧ IsLocalMin (f p m) β

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- (1) f(α) - f(β) = 4(p² - m)^{3/2}。 -/
theorem part1 (p m α β : ℝ) (h : Cond p m α β) :
    f p m α - f p m β = 4 * (p ^ 2 - m) ^ ((3 : ℝ) / 2) := by
  sorry

/-- (2) p, m が f(α) - f(β) = 4 を満たしながら動くとき，曲線 y = f(x) の変曲点の軌跡は
曲線 y = x³ - 3x。 -/
theorem part2 :
    {Q : ℝ × ℝ | ∃ p m α β, Cond p m α β ∧ f p m α - f p m β = 4 ∧
      IsInflectionPoint (f p m) Q} = {Q | Q.2 = Q.1 ^ 3 - 3 * Q.1} := by
  sorry

end NyushiMath.Osaka.Y2025.Science.Problem02
