module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/LateMedicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.LateMedicine.Problem04

open Real

/-- 関数 f(x) = ∫_0^√(log x) e^(t²) dt（x > 1 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := ∫ t in 0..√(log x), exp (t ^ 2)

/-- (2) の条件：g は x > 1 で連続で，p > 1，q > 1 をみたす任意の実数 p，q に対して
∫_√(log p)^√(log q) e^(x²) dx = ∫_p^q g(x) dx が成り立つ。 -/
def IsG (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ioi 1) ∧ ∀ p q, 1 < p → 1 < q →
    ∫ x in √(log p)..√(log q), exp (x ^ 2) = ∫ x in p..q, g x

/-- (1) x > 1 で f は微分可能で，f'(x) = 1/(2√(log x))。 -/
theorem part1 {x : ℝ} (hx : 1 < x) : HasDerivAt f (1 / (2 * √(log x))) x := by
  sorry

/-- (2) 条件をみたす連続関数 g は，g(x) = 1/(2√(log x))（x > 1）である。 -/
theorem part2 (g : ℝ → ℝ) : IsG g ↔ ∀ x, 1 < x → g x = 1 / (2 * √(log x)) := by
  sorry

/-- (3) 1 < a < b のとき，
∫_a^b √(log x) dx + ∫_√(log a)^√(log b) e^(x²) dx = b√(log b) - a√(log a)。 -/
theorem part3 {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    (∫ x in a..b, √(log x)) + ∫ x in √(log a)..√(log b), exp (x ^ 2) =
      b * √(log b) - a * √(log a) := by
  sorry

end NyushiMath.OMPU.Y2026.LateMedicine.Problem04
