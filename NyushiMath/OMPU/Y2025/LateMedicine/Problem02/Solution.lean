module

public import Mathlib

/-!
# 大阪医科薬科大学 2025年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.LateMedicine.Problem02

open Complex
open scoped Real

/-- 複素数 z = cos(2π/7) + i sin(2π/7)。 -/
noncomputable def z : ℂ := Real.cos (2 / 7 * π) + I * Real.sin (2 / 7 * π)

/-- (1) z⁵⁶⁷ + 1/z⁵⁶⁷ の値は 2 である。 -/
theorem part1 : z ^ 567 + 1 / z ^ 567 = 2 := by
  sorry

/-- (2) (z + z² + z⁴)(z³ + z⁵ + z⁶) の値は 2 である。 -/
theorem part2 : (z + z ^ 2 + z ^ 4) * (z ^ 3 + z ^ 5 + z ^ 6) = 2 := by
  sorry

/-- (3) z + z² + z³ の実部の値は -1/2 である。 -/
theorem part3 : (z + z ^ 2 + z ^ 3).re = -1 / 2 := by
  sorry

end NyushiMath.OMPU.Y2025.LateMedicine.Problem02
