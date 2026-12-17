module

public import Mathlib

/-!
# 北海道大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.LateScience.Problem01

/-- 関数 f(x) = 2x + 8/x²（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 2 * x + 8 / x ^ 2

/-- 関数 g(x) = x²/2 + 8/x（x > 0 で考える）。 -/
noncomputable def g (x : ℝ) : ℝ := x ^ 2 / 2 + 8 / x

/-- (1) x > 0 で f(x) ≥ g(x) となる x の範囲は 0 < x ≤ 2。 -/
theorem part1 (x : ℝ) : (0 < x ∧ g x ≤ f x) ↔ x ∈ Set.Ioc 0 2 := by
  sorry

/-- (2) ∫₁⁴ |f(x) - g(x)| dx = 7/6。 -/
theorem part2 : ∫ x in (1 : ℝ)..4, |f x - g x| = 7 / 6 := by
  sorry

end NyushiMath.Hokkaido.Y2026.LateScience.Problem01
