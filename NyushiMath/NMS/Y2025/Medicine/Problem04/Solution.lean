module

public import Mathlib

/-!
# 日本医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2025.Medicine.Problem04

open Real

/-! ### 問1 偶関数と奇関数 -/

/-- 関数 b(x) = (1/2){a(x) + a(-x)}。 -/
noncomputable def b (a : ℝ → ℝ) (x : ℝ) : ℝ := 1 / 2 * (a x + a (-x))

/-- 関数 c(x) = (1/2){a(x) - a(-x)}。 -/
noncomputable def c (a : ℝ → ℝ) (x : ℝ) : ℝ := 1 / 2 * (a x - a (-x))

/-- 問1 b(x) は x の偶関数，c(x) は x の奇関数である。 -/
theorem part1 (a : ℝ → ℝ) : Function.Even (b a) ∧ Function.Odd (c a) := by
  sorry

/-! ### 問2，問3 積分の等式を満たす関数 -/

/-- 関数 g(x) = eˣ/(1 + eˣ) + sin x/(3 + cos x)。 -/
noncomputable def g (x : ℝ) : ℝ := exp x / (1 + exp x) + sin x / (3 + cos x)

/-- 関数 f の条件：連続で，(i) f(0) = 2，
(ii) すべての実数 x，h に対して f(x + h) + ∫_x^{x+h} g(t)f(t) dt = f(x)。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ f 0 = 2 ∧ ∀ x h, f (x + h) + ∫ t in x..x + h, g t * f t = f x

/-- 条件を満たす関数 f が存在する。 -/
theorem exists_isF : ∃ f, IsF f := by
  sorry

/-- 問2 (1) f は微分可能で，f'(x) = -g(x)f(x)。 -/
theorem part2_1 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) : HasDerivAt f (-g x * f x) x := by
  sorry

/-- 問2 (2) g の原始関数 G で G(0) = 0 を満たすものは G(x) = log(2(1 + eˣ)/(3 + cos x)) である。 -/
theorem part2_2 (G : ℝ → ℝ) :
    ((∀ x, HasDerivAt G (g x) x) ∧ G 0 = 0) ↔
      ∀ x, G x = log (2 * (1 + exp x) / (3 + cos x)) := by
  sorry

/-- 問2 (3) f(x) = (3 + cos x)/(1 + eˣ)。 -/
theorem part2_3 {f : ℝ → ℝ} (hf : IsF f) (x : ℝ) : f x = (3 + cos x) / (1 + exp x) := by
  sorry

/-- 問3 I = ∫_{-π}^{π} f(x) dx = 3π。 -/
theorem part3 {f : ℝ → ℝ} (hf : IsF f) : ∫ x in -π..π, f x = 3 * π := by
  sorry

end NyushiMath.NMS.Y2025.Medicine.Problem04
