module

public import Mathlib

/-!
# 神戸大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem05

open Real Set

/-- 関数 f(x) = a sin x + sin 2x（定義域 0 < x < 2π は主定理で `Ioo 0 (2 * π)` に制限する）。 -/
noncomputable def f (a x : ℝ) : ℝ := a * sin x + sin (2 * x)

/-- (2) の対象：0 < x < 2π のうち，f(x) が極大となる x 全体。 -/
def localMaxPoints (a : ℝ) : Set ℝ := {x ∈ Ioo 0 (2 * π) | IsLocalMax (f a) x}

/-- (1) a ≧ 0，0 < b < 2π，f'(b) = 0 のとき，0 ≦ a ≦ 2 なら cos b = (-a ± √(a² + 32))/8，
a > 2 なら cos b = (-a + √(a² + 32))/8（いずれの値も実際にとられる）。 -/
theorem part1 (a : ℝ) (ha : 0 ≤ a) (c : ℝ) :
    (∃ b ∈ Ioo 0 (2 * π), HasDerivAt (f a) 0 b ∧ cos b = c) ↔
      (a ≤ 2 ∧ (c = (-a + √(a ^ 2 + 32)) / 8 ∨ c = (-a - √(a ^ 2 + 32)) / 8)) ∨
        (2 < a ∧ c = (-a + √(a ^ 2 + 32)) / 8) := by
  sorry

/-- (2) a ≧ 0 のとき，f(x) が極大となる x の個数は，0 ≦ a < 2 なら 2 個，a ≧ 2 なら 1 個。 -/
theorem part2 (a : ℝ) (ha : 0 ≤ a) :
    (a < 2 → (localMaxPoints a).encard = 2) ∧ (2 ≤ a → (localMaxPoints a).encard = 1) := by
  sorry

end NyushiMath.Kobe.Y2026.LateScience.Problem05
