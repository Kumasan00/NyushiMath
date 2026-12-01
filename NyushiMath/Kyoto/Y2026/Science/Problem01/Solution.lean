module

public import Mathlib

/-!
# 京都大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Science/Problem01/README.md)

実数の組 (a, k) を `ℝ × ℝ` の点 (a, k) と同一視して図示する。
y = f(x) は関数のグラフなので，y = k との共有点は f(x) = k をみたす x と1対1に対応する。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Science.Problem01

/-- f(x) = 1 / (x² (log(a/x))²)（0 < x < 1 で考える）。 -/
noncomputable def f (a x : ℝ) : ℝ := 1 / (x ^ 2 * Real.log (a / x) ^ 2)

/-- 条件：a > 1，y = f(x)（0 < x < 1）と y = k のグラフの共有点がちょうど2個。 -/
def Cond (a k : ℝ) : Prop := 1 < a ∧ {x | x ∈ Set.Ioo 0 1 ∧ f a x = k}.ncard = 2

/-- 共有点がちょうど2個となる (a, k) の集合は，1 < a < e かつ (e/a)² < k < 1/(log a)² の部分である。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} =
      {p | 1 < p.1 ∧ p.1 < Real.exp 1 ∧
        (Real.exp 1 / p.1) ^ 2 < p.2 ∧ p.2 < 1 / Real.log p.1 ^ 2} := by
  sorry

end NyushiMath.Kyoto.Y2026.Science.Problem01
