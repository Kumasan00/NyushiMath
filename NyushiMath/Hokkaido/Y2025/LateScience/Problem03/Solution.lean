module

public import Mathlib

/-!
# 北海道大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.LateScience.Problem03

open Real

/-- 設定：0 < α < π/2，0 < β < π/2 で，tan α と 3 tan β が方程式 x⁶ + mx³ + 27 = 0 の解。 -/
def Setting (m α β : ℝ) : Prop :=
  α ∈ Set.Ioo 0 (π / 2) ∧ β ∈ Set.Ioo 0 (π / 2) ∧
    tan α ^ 6 + m * tan α ^ 3 + 27 = 0 ∧ (3 * tan β) ^ 6 + m * (3 * tan β) ^ 3 + 27 = 0

/-- 設定を満たし，tan α ≠ 3 tan β となる m，α，β が存在する。 -/
theorem exists_setting : ∃ m α β, Setting m α β ∧ tan α ≠ 3 * tan β := by
  sorry

/-- (1) m ≤ -6√3 であり，等号が成立するのは α = π/3，β = π/6 のときに限る。 -/
theorem part1 (m α β : ℝ) (h : Setting m α β) :
    m ≤ -6 * √3 ∧ (m = -6 * √3 ↔ α = π / 3 ∧ β = π / 6) := by
  sorry

/-- (2) tan α ≠ 3 tan β のとき，α + β = π/2。 -/
theorem part2 (m α β : ℝ) (h : Setting m α β) (hne : tan α ≠ 3 * tan β) :
    α + β = π / 2 := by
  sorry

/-- (3) tan α ≠ 3 tan β のとき，S = 2 sin α cos β のとりうる値の範囲は 0 < S < 3/2 または
3/2 < S < 2。 -/
theorem part3 (S : ℝ) :
    (∃ m α β, Setting m α β ∧ tan α ≠ 3 * tan β ∧ 2 * sin α * cos β = S) ↔
      S ∈ Set.Ioo 0 (3 / 2) ∪ Set.Ioo (3 / 2) 2 := by
  sorry

end NyushiMath.Hokkaido.Y2025.LateScience.Problem03
