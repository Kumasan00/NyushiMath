module

public import Mathlib

/-!
# 2025年度入試 理科 第2問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem02

open Filter Topology

/-- (1) x > 0 のとき log x ≤ x - 1。 -/
theorem part1 (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := by
  sorry

/-- (2) n ∫₁² log((1 + x^(1/n))/2) dx → log 2 - 1/2。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ n * ∫ x in (1 : ℝ)..2, Real.log ((1 + x ^ ((1 : ℝ) / n)) / 2))
      atTop (𝓝 (Real.log 2 - 1 / 2)) := by
  sorry

end TodaiMath.Y2025.Science.Problem02
