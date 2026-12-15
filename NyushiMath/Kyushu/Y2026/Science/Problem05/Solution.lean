module

public import Mathlib

/-!
# 九州大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Science.Problem05

open Filter Real Topology

/-- 関数 f(x) = ∫_x^{x+1} log(4t² + 1) dt。 -/
noncomputable def f (x : ℝ) : ℝ := ∫ t in x..x + 1, log (4 * t ^ 2 + 1)

/-- (1) f が極値をとるのは x = -1/2 のときだけで，そこで極小値 log 2 + π/2 - 2 をとる
（極大値はとらない）。 -/
theorem part1 :
    {x | IsLocalMin f x} = {-1 / 2} ∧ {x | IsLocalMax f x} = ∅ ∧
      f (-1 / 2) = log 2 + π / 2 - 2 := by
  sorry

/-- (2) x → ∞ のとき x{f(x) - f(x - 1)} → 2。 -/
theorem part2 : Tendsto (fun x ↦ x * (f x - f (x - 1))) atTop (𝓝 2) := by
  sorry

end NyushiMath.Kyushu.Y2026.Science.Problem05
