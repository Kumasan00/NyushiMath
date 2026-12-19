module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateScience/Problem01/README.md)

y = f(x) は関数のグラフなので，y = k との共有点は f(x) = k をみたす x（0 < x < √2）と
1対1に対応する。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateScience.Problem01

/-- 関数 f(x) = a√(2 - x²) + x√(2 - a²)（0 < x < √2 で考える）。 -/
noncomputable def f (a x : ℝ) : ℝ := a * √(2 - x ^ 2) + x * √(2 - a ^ 2)

/-- (1) 0 < x < √2 で，f が極大となるのは x = √(2 - a²) だけで極大値は 2，極小となる x はない。 -/
theorem part1 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < √2) :
    {x ∈ Set.Ioo 0 √2 | IsLocalMax (f a) x} = {√(2 - a ^ 2)} ∧ f a √(2 - a ^ 2) = 2 ∧
      {x ∈ Set.Ioo 0 √2 | IsLocalMin (f a) x} = ∅ := by
  sorry

/-- (2) y = f(x)（0 < x < √2）のグラフと直線 y = k の共有点がただ1つであるのは，
0 < a < 1 のとき √2 a < k ≤ √(4 - 2a²) または k = 2，a = 1 のとき k = 2，
1 < a < √2 のとき √(4 - 2a²) < k ≤ √2 a または k = 2。 -/
theorem part2 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < √2) (k : ℝ) :
    {x ∈ Set.Ioo 0 √2 | f a x = k}.encard = 1 ↔
      (a < 1 ∧ (√2 * a < k ∧ k ≤ √(4 - 2 * a ^ 2) ∨ k = 2)) ∨
      (a = 1 ∧ k = 2) ∨
      (1 < a ∧ (√(4 - 2 * a ^ 2) < k ∧ k ≤ √2 * a ∨ k = 2)) := by
  sorry

end NyushiMath.YNU.Y2025.LateScience.Problem01
