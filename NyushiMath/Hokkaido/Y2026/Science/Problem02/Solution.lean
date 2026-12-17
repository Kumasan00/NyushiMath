module

public import Mathlib

/-!
# 北海道大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem02

open Filter Real Topology

/-- 関数 f(x) = ∫_0^x {sin(x - t) - t/4}² dt。 -/
noncomputable def f (x : ℝ) : ℝ := ∫ t in 0..x, (sin (x - t) - t / 4) ^ 2

/-- (1) ∫_0^x t sin(x - t) dt = x - sin x。 -/
theorem part1 (x : ℝ) : ∫ t in 0..x, t * sin (x - t) = x - sin x := by
  sorry

/-- (2) f(x) = (sin x)/2 - (sin 2x)/4 + x³/48。 -/
theorem part2 (x : ℝ) : f x = sin x / 2 - sin (2 * x) / 4 + x ^ 3 / 48 := by
  sorry

/-- (3) x → 0 のとき f(x)/x³ → 13/48。 -/
theorem part3 : Tendsto (fun x ↦ f x / x ^ 3) (𝓝[≠] 0) (𝓝 (13 / 48)) := by
  sorry

end NyushiMath.Hokkaido.Y2026.Science.Problem02
