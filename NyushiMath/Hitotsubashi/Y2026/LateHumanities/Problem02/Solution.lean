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

/-- 命題が真なら a ≤ -3/4：a > -3/4 とすると x = 1/2 は x² - 2x - a = -3/4 - a ≤ 0 を満たすが、
x² - 2ax - 1 = -3/4 - a < 0 となり反例になる。 -/
theorem le_of_cond {a : ℝ} (h : Cond a) : a ≤ -3 / 4 := by
  by_contra! hlt
  have := h (1 / 2) (by linarith)
  linarith

/-- a ≤ -3/4 のとき、x² - 2x - a ≤ 0 を満たす x は (x - 1/2)(x - 3/2) ≤ 0 より x ≥ 1/2。 -/
theorem half_le_of_le {a x : ℝ} (ha : a ≤ -3 / 4) (hx : x ^ 2 - 2 * x - a ≤ 0) :
    1 / 2 ≤ x := by
  nlinarith

/-- a ≤ -3/4 のとき命題は真：x ≥ 1/2 より
x² - 2ax - 1 ≥ x² + (3/2)x - 1 = (x + 2)(x - 1/2) ≥ 0。 -/
theorem cond_of_le {a : ℝ} (ha : a ≤ -3 / 4) : Cond a := by
  intro x hx
  have hx' := half_le_of_le ha hx
  nlinarith

/-- 命題が真となる a（a ≥ -1）の値の範囲は -1 ≤ a ≤ -3/4。 -/
theorem main (a : ℝ) (ha : -1 ≤ a) : Cond a ↔ a ∈ Set.Icc (-1) (-3 / 4) :=
  ⟨fun h => ⟨ha, le_of_cond h⟩, fun h => cond_of_le h.2⟩

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem02
