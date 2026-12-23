module

public import Mathlib

/-!
# 奈良県立医科大学 2026年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2026/LateMedicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2026.LateMedicine.Problem01

open Real

/-- (1) の条件：a₁ + a₂ + a₃ + a₄ + a₅ ≧ 3，a₅ ≧ (3/2)a₁，a₄ + a₅ ≧ (1/2)a₁ + a₂。 -/
def Cond (a₁ a₂ a₃ a₄ a₅ : ℝ) : Prop :=
  a₁ + a₂ + a₃ + a₄ + a₅ ≥ 3 ∧ a₅ ≥ 3 / 2 * a₁ ∧ a₄ + a₅ ≥ 1 / 2 * a₁ + a₂

/-- (1) で最小値を求める式 a₁ + 3a₂ + 5a₃ + 7a₄ + 9a₅。 -/
def value (a₁ a₂ a₃ a₄ a₅ : ℝ) : ℝ := a₁ + 3 * a₂ + 5 * a₃ + 7 * a₄ + 9 * a₅

/-- (1) a₁ + 3a₂ + 5a₃ + 7a₄ + 9a₅ の最小値は 15 で，それを与える (a₁, a₂, a₃, a₄, a₅) のうち
a₂ = a₃ = a₅ であるものは (1/2, 3/4, 3/4, 1/4, 3/4) だけである。 -/
theorem part1 :
    IsLeast {v | ∃ a₁ a₂ a₃ a₄ a₅, Cond a₁ a₂ a₃ a₄ a₅ ∧ value a₁ a₂ a₃ a₄ a₅ = v} 15 ∧
      {(a₁, a₂, a₃, a₄, a₅) : ℝ × ℝ × ℝ × ℝ × ℝ |
        Cond a₁ a₂ a₃ a₄ a₅ ∧ value a₁ a₂ a₃ a₄ a₅ = 15 ∧ a₂ = a₃ ∧ a₃ = a₅} =
      {(1 / 2, 3 / 4, 3 / 4, 1 / 4, 3 / 4)} := by
  sorry

/-- (2) a が実数全体を動くとき，-π から π までの (a cos x - |x|)² の積分の最小値は
2π³/3 - 16/π である。 -/
theorem part2 :
    IsLeast (Set.range fun a : ℝ ↦ ∫ x in (-π)..π, (a * cos x - |x|) ^ 2)
      (2 * π ^ 3 / 3 - 16 / π) := by
  sorry

/-- (3) の α = √3 - √2。 -/
noncomputable def α : ℝ := √3 - √2

/-- (3) の条件：実数 a，b を係数とする 4 次方程式 x⁴ + ax² + b = 0 が α を解に持つ。 -/
def HasRootα (a b : ℝ) : Prop := α ^ 4 + a * α ^ 2 + b = 0

/-- α² = 5 - 2√6。 -/
theorem α_sq : α ^ 2 = 5 - 2 * √6 := by
  have h₆ : √6 = √3 * √2 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have h₃ : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h₂ : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [α, h₆]
  linear_combination h₃ + h₂

/-- α⁴ = 49 - 20√6。 -/
theorem α_pow_four : α ^ 4 = 49 - 20 * √6 := by
  have h₆ : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  calc α ^ 4 = (α ^ 2) ^ 2 := by ring
    _ = 49 - 20 * √6 := by rw [α_sq]; linear_combination 4 * h₆

/-- (3) x⁴ + ax² + b = 0 が α を解に持つのは b = -(5 - 2√6)a - (49 - 20√6) のときに限る。
とくに x⁴ - 10x² + 1 = 0（a = -10，b = 1）と x⁴ - (5 - 2√6)x² = 0（a = -(5 - 2√6)，b = 0）は，
α を解に持つ相異なる 2 つの方程式である（2 つの選び方は一意でなく，これは例）。 -/
theorem part3 :
    (∀ a b, HasRootα a b ↔ b = -(5 - 2 * √6) * a - (49 - 20 * √6)) ∧
      HasRootα (-10) 1 ∧ HasRootα (-(5 - 2 * √6)) 0 ∧
        ((-10, 1) : ℝ × ℝ) ≠ (-(5 - 2 * √6), 0) := by
  sorry

end NyushiMath.NaraMed.Y2026.LateMedicine.Problem01
