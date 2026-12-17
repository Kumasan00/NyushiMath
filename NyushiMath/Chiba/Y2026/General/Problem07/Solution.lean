module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第7問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem07/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem07

open Complex Real

/-- 複素数 z = (1 + i)/√2。 -/
noncomputable def z : ℂ := (1 + I) / (√2 : ℝ)

/-- (1) 整数 n に対して zⁿ = cos(nπ/4) + i sin(nπ/4)。 -/
theorem part1 (n : ℤ) :
    z ^ n = (Real.cos (n * π / 4) : ℂ) + I * (Real.sin (n * π / 4) : ℂ) := by
  sorry

/-- (2) |a₀ + a₁z| = 1 となる整数の組 (a₀, a₁) は (1, 0)，(-1, 0)，(0, 1)，(0, -1)。 -/
theorem part2 :
    {(a₀, a₁) : ℤ × ℤ | ‖(a₀ : ℂ) + a₁ * z‖ = 1} = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  sorry

/-- (3) の条件：w はある整数 a₀, a₁, …, aₙ（n ≥ 0）により w = a₀ + a₁z + ⋯ + aₙzⁿ と表される。 -/
def IsIntPoly (w : ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin (n + 1) → ℤ), w = ∑ k : Fin (n + 1), (a k : ℂ) * z ^ (k : ℕ)

/-- (3) |w| = 1 かつ整数 a₀, …, aₙ により w = a₀ + a₁z + ⋯ + aₙzⁿ と表される w は
z^k（k = 0, 1, …, 7）。 -/
theorem part3 : {w : ℂ | ‖w‖ = 1 ∧ IsIntPoly w} = {w | ∃ k : ℕ, k ≤ 7 ∧ w = z ^ k} := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem07
