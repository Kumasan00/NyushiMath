module

public import Mathlib

/-!
# 奈良県立医科大学 2025年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2025/LateMedicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2025.LateMedicine.Problem01

open Filter Topology

/-- 関数 w(x) = sin πx（0 ≤ x ≤ 1）。 -/
noncomputable def w (x : ℝ) : ℝ := Real.sin (Real.pi * x)

/-- 数列 cₙ = ∫₀¹ xⁿ w(x) dx（n ≥ 0）。 -/
noncomputable def c (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ n * w x

/-- (1) 極限値 lim cₙ は 0。 -/
theorem part1 : Tendsto c atTop (𝓝 0) := by
  sorry

/-- (2) n ≥ 2 のとき cₙ = 1/π - (n(n - 1)/π²) cₙ₋₂。 -/
theorem part2 {n : ℕ} (hn : 2 ≤ n) :
    c n = 1 / Real.pi - n * (n - 1) / Real.pi ^ 2 * c (n - 2) := by
  sorry

/-- (3) 極限値 lim n²cₙ は π。 -/
theorem part3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * c n) atTop (𝓝 Real.pi) := by
  sorry

end NyushiMath.NaraMed.Y2025.LateMedicine.Problem01
