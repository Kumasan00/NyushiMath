module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem02/README.md)

実数係数の多項式 f(x) は `ℝ[X]` の元とし，x についての等式はすべての実数 x で成り立つ等式として
書く。
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem02

open Polynomial

/-- 条件：ある実数 r に対し，f(x)² = 4∫₀ˣ t f(t) dt + rx + 1 を満たす。 -/
def Cond (f : ℝ[X]) : Prop :=
  ∃ r : ℝ, ∀ x : ℝ, f.eval x ^ 2 = 4 * (∫ t in (0 : ℝ)..x, t * f.eval t) + r * x + 1

/-- 条件を満たす f(x) は x² + 1 と x² - 1 である。 -/
theorem main (f : ℝ[X]) : Cond f ↔ f = X ^ 2 + 1 ∨ f = X ^ 2 - 1 := by
  sorry

end NyushiMath.Chiba.Y2026.LateScience.Problem02
