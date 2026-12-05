module

public import Mathlib

/-!
# 3次関数の極値の差

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 極値の差の公式：f(x) = ax³ + bx² + cx + d の導関数 f'(x) = 3ax² + 2bx + c が
  相異なる2つの零点 α, β をもつとき，f(β) - f(α) = -(a/2)(β - α)³。
  f'(x) = 3a(x - α)(x - β) を α から β まで積分して 1/6公式を使うのと同じ値。
-/

@[expose] public section

namespace NyushiMath

/-- 極値の差の公式：α ≠ β が f'(x) = 3ax² + 2bx + c の零点のとき，
f(x) = ax³ + bx² + cx + d について f(β) - f(α) = -(a/2)(β - α)³。 -/
theorem cubic_sub_of_deriv_eq_zero {a b c d α β : ℝ} (hαβ : α ≠ β)
    (hα : 3 * a * α ^ 2 + 2 * b * α + c = 0) (hβ : 3 * a * β ^ 2 + 2 * b * β + c = 0) :
    (a * β ^ 3 + b * β ^ 2 + c * β + d) - (a * α ^ 3 + b * α ^ 2 + c * α + d) =
      -(a / 2) * (β - α) ^ 3 := by
  -- 解と係数の関係：2b = -3a(α + β)，c = 3aαβ。
  have hs : 3 * a * (α + β) + 2 * b = 0 := by
    have h : (α - β) * (3 * a * (α + β) + 2 * b) = 0 := by linear_combination hα - hβ
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hαβ)
  have hp : c = 3 * a * (α * β) := by linear_combination hα - α * hs
  linear_combination (β - α) * hp + (β ^ 2 - α ^ 2) / 2 * hs

end NyushiMath
