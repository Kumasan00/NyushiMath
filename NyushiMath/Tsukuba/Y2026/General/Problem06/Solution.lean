module

public import Mathlib

/-!
# 筑波大学 2026年度入試 文理共通 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem06

open Real

/-- 関数 f の条件：導関数 f'(x) および第2次導関数 f''(x) をもち（f，f' が微分可能），
すべての実数 x について f(x) = eˣ cos x - ∫₀ˣ f(t) sin(t - x) dt を満たす。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
    ∀ x, f x = exp x * cos x - ∫ t in (0 : ℝ)..x, f t * sin (t - x)

/-- 条件を満たす関数 f が存在する。 -/
theorem exists_isF : ∃ f, IsF f := by
  sorry

/-- (1) ∫₀ˣ eᵗ cos t dt = (eˣ(sin x + cos x) - 1)/2，∫₀ˣ eᵗ sin t dt = (eˣ(sin x - cos x) + 1)/2。 -/
theorem part1 (x : ℝ) :
    ∫ t in (0 : ℝ)..x, exp t * cos t = (exp x * (sin x + cos x) - 1) / 2 ∧
      ∫ t in (0 : ℝ)..x, exp t * sin t = (exp x * (sin x - cos x) + 1) / 2 := by
  sorry

/-- (2) f(0) = 1，f'(0) = 1，f''(0) = 1。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f) :
    f 0 = 1 ∧ deriv f 0 = 1 ∧ deriv (deriv f) 0 = 1 := by
  sorry

/-- (3) f''(x) = eˣ(cos x - 2 sin x)。 -/
theorem part3 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) :
    deriv (deriv f) x = exp x * (cos x - 2 * sin x) := by
  sorry

/-- (4) f(x) = eˣ(cos x + (1/2) sin x) - x/2。 -/
theorem part4 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) :
    f x = exp x * (cos x + 1 / 2 * sin x) - x / 2 := by
  sorry

end NyushiMath.Tsukuba.Y2026.General.Problem06
