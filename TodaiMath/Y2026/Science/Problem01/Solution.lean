module

public import Mathlib

/-!
# 2026年度入試 理科 第1問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2026.Science.Problem01

open Real

/-- f(θ) = sin θ - θ + θ³/6。 -/
noncomputable def f (θ : ℝ) : ℝ := sin θ - θ + θ ^ 3 / 6

/-- (1) -1 ≤ θ ≤ 1 における最大値は M = sin 1 - 5/6，最小値は m = 5/6 - sin 1。 -/
theorem part1 :
    IsGreatest (f '' Set.Icc (-1) 1) (sin 1 - 5 / 6) ∧
      IsLeast (f '' Set.Icc (-1) 1) (5 / 6 - sin 1) := by
  sorry

/-- (2) 7π/8 ≤ ∫₀^{2π} sin(cos x - x) dx ≤ 7π/8 + 4M（M = sin 1 - 5/6）。 -/
theorem part2 :
    7 / 8 * π ≤ ∫ x in (0 : ℝ)..2 * π, sin (cos x - x) ∧
      ∫ x in (0 : ℝ)..2 * π, sin (cos x - x) ≤ 7 / 8 * π + 4 * (sin 1 - 5 / 6) := by
  sorry

end TodaiMath.Y2026.Science.Problem01
