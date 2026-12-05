module

public import Mathlib

/-!
# 名古屋大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Science.Problem01

open Filter Topology Real

/-! ### (1) g を最大にする点の一意存在 -/

/-- f の条件：f は導関数 f'(x) および第2次導関数 f''(x) をもち，すべての x に対し f''(x) > 0。 -/
def HasPosSecondDeriv (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ ∀ x, 0 < deriv (deriv f) x

/-- 関数 g(x) = cx - f(x)。 -/
def g (f : ℝ → ℝ) (c x : ℝ) : ℝ := c * x - f x

/-- (1) f'' > 0 で lim_{x→-∞} f'(x) = a，lim_{x→∞} f'(x) = b（a < b）のとき，a < c < b ならば
g(x) = cx - f(x) の値を最大にする x = x₀ がただひとつ存在する。 -/
theorem part1 (f : ℝ → ℝ) (hf : HasPosSecondDeriv f) (a b : ℝ)
    (ha : Tendsto (deriv f) atBot (𝓝 a)) (hb : Tendsto (deriv f) atTop (𝓝 b)) (hab : a < b)
    (c : ℝ) (hac : a < c) (hcb : c < b) :
    ∃! x₀, ∀ x, g f c x ≤ g f c x₀ := by
  sorry

/-! ### (2) f(x) = log((eˣ + e⁻ˣ)/2) の f'' と極限値 -/

/-- 関数 f(x) = log((eˣ + e⁻ˣ)/2)。 -/
noncomputable def f (x : ℝ) : ℝ := log ((exp x + exp (-x)) / 2)

/-- (2) すべての x に対し f''(x) > 0 であり，極限値は a = -1，b = 1。 -/
theorem part2 :
    (∀ x, 0 < deriv (deriv f) x) ∧
      Tendsto (deriv f) atBot (𝓝 (-1)) ∧ Tendsto (deriv f) atTop (𝓝 1) := by
  sorry

/-! ### (3) x₀ と g(x₀) -/

/-- (3) の対象：(2) の f に対し g(x) = cx - f(x) の値を最大にする x₀ 全体（(1) の x₀）。 -/
def maximizers (c : ℝ) : Set ℝ := {x₀ | ∀ x, g f c x ≤ g f c x₀}

/-- (3) -1 < c < 1（(2) の a = -1，b = 1 を代入）のとき，x₀ = (1/2) log((1 + c)/(1 - c))，
g(x₀) = (1/2){(1 + c) log(1 + c) + (1 - c) log(1 - c)}。 -/
theorem part3 (c : ℝ) (hc₁ : -1 < c) (hc₂ : c < 1) :
    maximizers c = {1 / 2 * log ((1 + c) / (1 - c))} ∧
      ∀ x₀ ∈ maximizers c, g f c x₀ = 1 / 2 * ((1 + c) * log (1 + c) + (1 - c) * log (1 - c)) := by
  sorry

end NyushiMath.Nagoya.Y2025.Science.Problem01
