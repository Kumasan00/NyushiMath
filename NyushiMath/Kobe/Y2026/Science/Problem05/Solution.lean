module

public import Mathlib

/-!
# 神戸大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem05

open MeasureTheory

/-- 条件：複素数 α は (1 + r²)α² - 2α + 1 = 0 をみたす。 -/
def IsRoot (r : ℝ) (α : ℂ) : Prop := (1 + (r : ℂ) ^ 2) * α ^ 2 - 2 * α + 1 = 0

/-- (1) の条件：中心 c，半径 ρ の円 C について，すべての正の実数 r に対して，
(1 + r²)α² - 2α + 1 = 0 をみたす A(α) は C 上にある。 -/
def IsC (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ α : ℂ, IsRoot r α → α ∈ Metric.sphere c ρ

/-- 三角形 OAB（O(0)，A(α)，B(1)）の面積。 -/
noncomputable def area (α : ℂ) : ℝ := (volume (convexHull ℝ {0, α, 1})).toReal

/-- t に対する三角形 OAB の面積が S：r = te^{-t} に対して (1 + r²)α² - 2α + 1 = 0 をみたす α で，
三角形 OAB の面積が S のものがある。 -/
def IsS (t S : ℝ) : Prop := ∃ α : ℂ, IsRoot (t * Real.exp (-t)) α ∧ area α = S

/-- (2) の対象：t が正の実数全体を動くときの三角形 OAB の面積の値全体。 -/
def areas : Set ℝ := {S | ∃ t, 0 < t ∧ IsS t S}

/-- (2) の対象：三角形 OAB の面積の最大値を与える t。 -/
def IsMaximizer (t : ℝ) : Prop := 0 < t ∧ ∃ S, IsS t S ∧ IsGreatest areas S

/-- (1) 条件をみたす円 C は存在し，その中心は 1/2，半径は 1/2 である。 -/
theorem part1 : {p : ℂ × ℝ | 0 < p.2 ∧ IsC p.1 p.2} = {(1 / 2, 1 / 2)} := by
  sorry

/-- (2) t > 0 における三角形 OAB の面積の最大値は e/(2(e² + 1))，それを与える t の値は 1。 -/
theorem part2 :
    IsGreatest areas (Real.exp 1 / (2 * (Real.exp 1 ^ 2 + 1))) ∧ ∀ t, IsMaximizer t ↔ t = 1 := by
  sorry

end NyushiMath.Kobe.Y2026.Science.Problem05
