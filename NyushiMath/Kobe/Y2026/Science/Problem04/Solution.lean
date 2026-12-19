module

public import Mathlib

/-!
# 神戸大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem04

open Real

/-- g(x) = ∫_a^x f(t) sin(x - t) dt。 -/
noncomputable def g (f : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ t in a..x, f t * sin (x - t)

/-- (1) g は x = a で微分可能で，g'(a) = 0。 -/
theorem part1 {f : ℝ → ℝ} {a : ℝ} (ha₀ : 0 ≤ a) (haπ : a ≤ π) (hf : Continuous f) :
    HasDerivAt (g f a) 0 a := by
  sorry

/-- (2) g は2回微分可能で，g''(x) = f(x) - g(x)。 -/
theorem part2 {f : ℝ → ℝ} {a : ℝ} (ha₀ : 0 ≤ a) (haπ : a ≤ π) (hf : Continuous f) :
    ∃ g' : ℝ → ℝ, (∀ x, HasDerivAt (g f a) (g' x) x) ∧
      ∀ x, HasDerivAt g' (f x - g f a x) x := by
  sorry

/-- (3) g(x) = sin x - sin² x であることは，f(x) = sin² x - 2cos² x かつ a = π/2 であるための
必要十分条件である。 -/
theorem part3 {f : ℝ → ℝ} {a : ℝ} (ha₀ : 0 ≤ a) (haπ : a ≤ π) (hf : Continuous f) :
    (∀ x, g f a x = sin x - sin x ^ 2) ↔
      (∀ x, f x = sin x ^ 2 - 2 * cos x ^ 2) ∧ a = π / 2 := by
  sorry

end NyushiMath.Kobe.Y2026.Science.Problem04
