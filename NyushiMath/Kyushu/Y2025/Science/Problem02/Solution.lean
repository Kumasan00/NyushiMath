module

public import Mathlib

/-!
# 九州大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Science.Problem02

open Real

/-- (1) y = tan x のとき，dy/dx = 1 + y²（tan x が定義される cos x ≠ 0 の点で）。 -/
theorem part1 (x y : ℝ) (hx : cos x ≠ 0) (hy : y = tan x) : HasDerivAt tan (1 + y ^ 2) x := by
  sorry

/-- (2) ∫₀^{π/4} (tan⁴x - tan²x - 2)/(tan²x - 4) dx = 1 - (1/2) log 3。 -/
theorem part2 :
    ∫ x in (0 : ℝ)..π / 4, (tan x ^ 4 - tan x ^ 2 - 2) / (tan x ^ 2 - 4) =
      1 - 1 / 2 * Real.log 3 := by
  sorry

end NyushiMath.Kyushu.Y2025.Science.Problem02
