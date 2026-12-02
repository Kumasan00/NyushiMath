module

public import Mathlib

/-!
# 京都大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem02/README.md)

実数の組 (a, b) を `ℝ × ℝ` の点 (a, b) と同一視して図示する。
実数係数の2次式 f(x) は次数がちょうど 2 の `ℝ[X]` の元とし，x についての恒等式は
すべての実数 x で成り立つ等式として書く。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem02

open Polynomial

/-- 条件 (∗)：ある実数係数の2次式 f(x) と実数 c に対して，x についての恒等式
x⁴/8 + ax³ + bx² = f(f(x)) + c が成り立つ。 -/
def Cond (a b : ℝ) : Prop :=
  ∃ f : ℝ[X], f.natDegree = 2 ∧ ∃ c : ℝ, ∀ x : ℝ,
    1 / 8 * x ^ 4 + a * x ^ 3 + b * x ^ 2 = f.eval (f.eval x) + c

/-- 条件 (∗) を満たす点 (a, b) 全体は，直線 a = 0 と放物線 b = 2a² の和集合である。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} = {p | p.1 = 0 ∨ p.2 = 2 * p.1 ^ 2} := by
  sorry

end NyushiMath.Kyoto.Y2025.Humanities.Problem02
