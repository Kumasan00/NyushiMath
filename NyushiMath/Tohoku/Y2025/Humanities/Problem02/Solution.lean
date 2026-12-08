module

public import Mathlib
public import NyushiMath.Tohoku.Y2025.Common.LogSequences.Solution

/-!
# 東北大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Humanities/Problem02/README.md)

理系 第2問と共通。設定と証明は `NyushiMath.Tohoku.Y2025.Common.LogSequences` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Humanities.Problem02

open NyushiMath.Tohoku.Y2025.Common.LogSequences

/-- (1) aₙ = log₂ xₙ，bₙ = log₂ yₙ とおくと，数列 {aₙ + k bₙ} が等比数列になるのは
k = -1, 2 のとき。 -/
theorem part1 {x y : ℕ → ℝ} (h : Seq x y) (k : ℝ) :
    IsGeometric (fun n ↦ Real.logb 2 (x n) + k * Real.logb 2 (y n)) ↔ k = -1 ∨ k = 2 :=
  Common.LogSequences.part1 h k

/-- (2) xₙ = 2^{(4ⁿ - 7ⁿ⁻¹)/3}。 -/
theorem part2 {x y : ℕ → ℝ} (h : Seq x y) {n : ℕ} (hn : 1 ≤ n) :
    x n = (2 : ℝ) ^ (((4 : ℝ) ^ n - 7 ^ (n - 1)) / 3) :=
  Common.LogSequences.part2 h hn

end NyushiMath.Tohoku.Y2025.Humanities.Problem02
