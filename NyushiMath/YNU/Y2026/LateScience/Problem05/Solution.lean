module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem05

open Filter Topology Real

/-- (1) (i) α > 0 のとき，任意の x ≥ 0 に対して 1/α - x/α² ≤ 1/(α + x) ≤ 1/α。 -/
theorem part1_1 (α : ℝ) (hα : 0 < α) (x : ℝ) (hx : 0 ≤ x) :
    1 / α - x / α ^ 2 ≤ 1 / (α + x) ∧ 1 / (α + x) ≤ 1 / α := by
  sorry

/-- (1) (ii) α > 0 のとき，任意の x ≥ 0 に対して
x/α - x²/(2α²) ≤ log(α + x) - log α ≤ x/α。 -/
theorem part1_2 (α : ℝ) (hα : 0 < α) (x : ℝ) (hx : 0 ≤ x) :
    x / α - x ^ 2 / (2 * α ^ 2) ≤ log (α + x) - log α ∧ log (α + x) - log α ≤ x / α := by
  sorry

/-- (2) α > 0 のとき，lim_{n→∞} ∫₀¹ log(α + xⁿ) dx = log α。 -/
theorem part2 (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, log (α + x ^ n)) atTop (𝓝 (log α)) := by
  sorry

/-- 定積分 Iₙ = ∫₀¹ 1/(α + xⁿ) dx（問題文では n = 1, 2, 3, … に対して定める。主張では
n → ∞ の極限でだけ使うので，n = 0 での値は主張に影響しない）。 -/
noncomputable def I (α : ℝ) (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, 1 / (α + x ^ n)

/-- (3) α > 0 のとき，lim_{n→∞} Iₙ = 1/α。 -/
theorem part3 (α : ℝ) (hα : 0 < α) : Tendsto (fun n ↦ I α n) atTop (𝓝 (1 / α)) := by
  sorry

/-- (4) α > 0 のとき，β = 1/α（(3) の答えを代入）として，
lim_{n→∞} n(β - Iₙ) = (1/α) log((α + 1)/α)。 -/
theorem part4 (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ n * (1 / α - I α n)) atTop (𝓝 (1 / α * log ((α + 1) / α))) := by
  sorry

end NyushiMath.YNU.Y2026.LateScience.Problem05
