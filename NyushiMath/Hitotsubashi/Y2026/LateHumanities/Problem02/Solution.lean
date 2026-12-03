module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem02

/-- 実数 x についての命題「x² - 2x - a ≤ 0 ⇒ x² - 2ax - 1 ≥ 0」が真。 -/
def Cond (a : ℝ) : Prop :=
  ∀ x : ℝ, x ^ 2 - 2 * x - a ≤ 0 → 0 ≤ x ^ 2 - 2 * a * x - 1

/-- 命題が真となる a（a ≥ -1）の値の範囲は -1 ≤ a ≤ -3/4。 -/
theorem main (a : ℝ) (ha : -1 ≤ a) : Cond a ↔ a ∈ Set.Icc (-1) (-3 / 4) := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem02
