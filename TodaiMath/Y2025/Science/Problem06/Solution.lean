module

public import Mathlib

/-!
# 2025年度入試 理科 第6問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem06/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem06

/-- 点 1/2 を中心とする半径 1/2 の円周から原点を除いた曲線 C。 -/
def C : Set ℂ := {z | ‖z - 1 / 2‖ = 1 / 2 ∧ z ≠ 0}

/-- C 上の相異なる α, β に対する 1/α² + 1/β² のとりうる範囲。 -/
def region : Set ℂ := {w | ∃ α ∈ C, ∃ β ∈ C, α ≠ β ∧ 1 / α ^ 2 + 1 / β ^ 2 = w}

/-- (1) C 上の z に対し 1/z の実部は 1。 -/
theorem part1 (z : ℂ) (hz : z ∈ C) : (1 / z).re = 1 := by
  sorry

/-- (2) 範囲は放物線 x = 2 - y²/8 の左側（境界を含まない）。 -/
theorem part2 : region = {w | w.re < 2 - w.im ^ 2 / 8} := by
  sorry

/-- (3) γ が (2) の範囲に属さないとき，1/γ の実部の最大値は 1/2，最小値は -1/16。 -/
theorem part3 :
    IsGreatest {x | ∃ γ ∉ region, (1 / γ).re = x} (1 / 2) ∧
      IsLeast {x | ∃ γ ∉ region, (1 / γ).re = x} (-1 / 16) := by
  sorry

end TodaiMath.Y2025.Science.Problem06
