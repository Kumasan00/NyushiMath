module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

open Real

namespace NyushiMath.YNU.Y2026.Science.Problem01

/-- 関数 f(x) = eˣ sin x。 -/
noncomputable def f (x : ℝ) : ℝ := exp x * sin x

/-- 関数 g(x) = eˣ cos x。 -/
noncomputable def g (x : ℝ) : ℝ := exp x * cos x

/-- (1) f'(x) = eˣ(sin x + cos x)，g'(x) = eˣ(cos x - sin x)。 -/
theorem part1 (x : ℝ) :
    HasDerivAt f (exp x * (sin x + cos x)) x ∧ HasDerivAt g (exp x * (cos x - sin x)) x := by
  sorry

/-- (2) ∫₀^π x eˣ sin x dx = ((π - 1)e^π - 1)/2。 -/
theorem part2 : ∫ x in (0 : ℝ)..π, x * exp x * sin x = ((π - 1) * exp π - 1) / 2 := by
  sorry

end NyushiMath.YNU.Y2026.Science.Problem01
