module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第9問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem09/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem09

/-- 関数 f の条件：3 次導関数 f'''(x) をもち（f，f'，f'' が微分可能），f'(0) = 0 であり，
すべての実数 x に対して f''(x) > 0，f'''(x) < 0。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Differentiable ℝ (deriv (deriv f)) ∧
    deriv f 0 = 0 ∧ (∀ x, 0 < deriv (deriv f) x) ∧ ∀ x, deriv (deriv (deriv f)) x < 0

/-- 条件を満たす関数 f が存在する。 -/
theorem exists_isF : ∃ f, IsF f := by
  sorry

/-- F = (f(b) + f(a))/2 · (b - a) - ∫_a^b f(x) dx。 -/
noncomputable def F (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f b + f a) / 2 * (b - a) - ∫ x in a..b, f x

/-- (1) F > 0。 -/
theorem part1 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < F f a b := by
  sorry

/-- (2) F < (1/2){f(a) - 2f((a + b)/2) + f(b)}(b - a)。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    F f a b < 1 / 2 * (f a - 2 * f ((a + b) / 2) + f b) * (b - a) := by
  sorry

/-- (3) f(a) - 2f((a + b)/2) + f(b) < (b - a)/2 · f'(b)。 -/
theorem part3 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    f a - 2 * f ((a + b) / 2) + f b < (b - a) / 2 * deriv f b := by
  sorry

/-- (4) F < (b - a)³/4 · f''(a)。 -/
theorem part4 {f : ℝ → ℝ} (hf : IsF f) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    F f a b < (b - a) ^ 3 / 4 * deriv (deriv f) a := by
  sorry


end NyushiMath.Chiba.Y2025.General.Problem09
