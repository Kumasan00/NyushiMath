module

public import Mathlib

/-!
# 神戸大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem01

open Real Set

/-- f(x) = sin(x + θ) cos x + 1（θ を固定した x の関数）。 -/
noncomputable def f (θ x : ℝ) : ℝ := sin (x + θ) * cos x + 1

/-- (1) θ = π/6 のとき，x = π/24 での f(x) の値は (5 + √2)/4。 -/
theorem part1 : f (π / 6) (π / 24) = (5 + √2) / 4 := by
  sorry

/-- g の条件：0 ≤ θ ≤ π/2 の各 θ について，g(θ) は f(x)（0 ≤ x ≤ π/2）の最大値。 -/
def IsG (g : ℝ → ℝ) : Prop := ∀ θ ∈ Icc 0 (π / 2), IsGreatest (f θ '' Icc 0 (π / 2)) (g θ)

/-- 各 θ について f(x)（0 ≤ x ≤ π/2）の最大値が存在する。したがって条件を満たす g が存在する。 -/
theorem exists_isG : ∃ g, IsG g := by
  sorry

/-- (2) g(θ) を f(x) の最大値とするとき，∫_0^{π/2} θ g(θ) dθ = 3π²/16 + 1/2。 -/
theorem part2 (g : ℝ → ℝ) (hg : IsG g) :
    ∫ θ in (0)..(π / 2), θ * g θ = 3 * π ^ 2 / 16 + 1 / 2 := by
  sorry

end NyushiMath.Kobe.Y2025.LateScience.Problem01
