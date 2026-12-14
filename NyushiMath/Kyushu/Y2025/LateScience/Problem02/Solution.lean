module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem02

open Filter Topology Set Real
open scoped ContDiff

/-- g，h の条件：0 ≤ 3x ≤ 1 で連続，0 < 3x < 1 で何回でも微分可能，0 ≤ 3x ≤ 1 で
sin(g(x)) = cos(h(x)) = 3x，g(0) = 0，h(0) = π/2，-π/2 ≤ g(x) ≤ π/2，0 ≤ h(x) ≤ π。 -/
def IsGH (g h : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc 0 (1 / 3)) ∧ ContinuousOn h (Icc 0 (1 / 3)) ∧
    ContDiffOn ℝ ∞ g (Ioo 0 (1 / 3)) ∧ ContDiffOn ℝ ∞ h (Ioo 0 (1 / 3)) ∧
    (∀ x ∈ Icc (0 : ℝ) (1 / 3), sin (g x) = 3 * x ∧ cos (h x) = 3 * x) ∧
    g 0 = 0 ∧ h 0 = π / 2 ∧
    (∀ x ∈ Icc (0 : ℝ) (1 / 3), g x ∈ Icc (-(π / 2)) (π / 2) ∧ h x ∈ Icc 0 π)

/-- f(x) = g(x)h(x)（0 < 3x < 1 上の関数として使う）。 -/
def f (g h : ℝ → ℝ) (x : ℝ) : ℝ := g x * h x

/-- 数列 {aₙ} の条件：n ≥ 1 で aₙ = lim_{x→+0} f⁽ⁿ⁾(x)（極限が存在して aₙ に等しい）。 -/
def IsA (g h : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ n → Tendsto (iteratedDeriv n (f g h)) (𝓝[>] 0) (𝓝 (a n))

/-- 条件を満たす g，h が存在する：g(x) = arcsin 3x，h(x) = arccos 3x。 -/
theorem exists_isGH : ∃ g h, IsGH g h := by
  sorry

/-- g，h が条件を満たすとき，n ≥ 1 で極限 lim_{x→+0} f⁽ⁿ⁾(x) が存在する。 -/
theorem exists_isA {g h : ℝ → ℝ} (hgh : IsGH g h) : ∃ a, IsA g h a := by
  sorry

/-- (1) 0 < 3x < 1 上で (9x² - 1)f⁽²⁾(x) + 9xf⁽¹⁾(x) = 18。 -/
theorem part1 {g h : ℝ → ℝ} (hgh : IsGH g h) :
    ∀ x ∈ Ioo (0 : ℝ) (1 / 3),
      (9 * x ^ 2 - 1) * iteratedDeriv 2 (f g h) x + 9 * x * iteratedDeriv 1 (f g h) x = 18 := by
  sorry

/-- (2) aₙ₊₂ = yₙaₙ を満たす yₙ は yₙ = 9n²。 -/
theorem part2 {g h : ℝ → ℝ} {a : ℕ → ℝ} (hgh : IsGH g h) (ha : IsA g h a) :
    ∀ n, 1 ≤ n → a (n + 2) = 9 * (n : ℝ) ^ 2 * a n := by
  sorry

end NyushiMath.Kyushu.Y2025.LateScience.Problem02
