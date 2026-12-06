module

public import Mathlib

/-!
# 対数をとる漸化式（東北大学 2025年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Common/LogSequences/README.md)

数列の添字は問題文どおり 1 から始める（`x 0`，`y 0` は使わない）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Common.LogSequences

/-- 正の実数からなる数列 {xₙ}，{yₙ} の定義：x₁ = 2，y₁ = 1/2，x_{n+1} = xₙ⁵ yₙ²，
y_{n+1} = xₙ yₙ⁶ (n = 1, 2, 3, …)。 -/
def Seq (x y : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < x n ∧ 0 < y n) ∧ x 1 = 2 ∧ y 1 = 1 / 2 ∧
    ∀ n ≥ 1, x (n + 1) = x n ^ 5 * y n ^ 2 ∧ y (n + 1) = x n * y n ^ 6

/-- 数列 {cₙ} (n = 1, 2, 3, …) が等比数列である：ある r について c_{n+1} = r cₙ (n = 1, 2, 3, …)。 -/
def IsGeometric (c : ℕ → ℝ) : Prop := ∃ r, ∀ n ≥ 1, c (n + 1) = r * c n

/-- (1) aₙ = log₂ xₙ，bₙ = log₂ yₙ とおくと，数列 {aₙ + k bₙ} が等比数列になるのは
k = -1, 2 のとき。 -/
theorem part1 {x y : ℕ → ℝ} (h : Seq x y) (k : ℝ) :
    IsGeometric (fun n ↦ Real.logb 2 (x n) + k * Real.logb 2 (y n)) ↔ k = -1 ∨ k = 2 := by
  sorry

/-- (2) xₙ = 2^{(4ⁿ - 7ⁿ⁻¹)/3}。 -/
theorem part2 {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    x n = (2 : ℝ) ^ (((4 : ℝ) ^ n - 7 ^ (n - 1)) / 3) := by
  sorry

end NyushiMath.Tohoku.Y2025.Common.LogSequences
