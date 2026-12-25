module

public import Mathlib

/-!
# 大阪医科薬科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.Medicine.Problem01

open Filter Real Topology

/-- (1) 極限値は 1/π。 -/
theorem part1 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / n ^ 2 * cos (k ^ 2 * π / (2 * n ^ 2)))
      atTop (𝓝 (1 / π)) := by
  sorry

/-- (2) の数列 a_n = Σ_{k=1}^n 2k sin((2k/n)π)（n = 1, 2, 3, …）。 -/
noncomputable def a (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 2 * k * sin (2 * k / n * π)

/-- (2) p を 2 以上の整数とするとき，a_n/n^p の極限は，p = 2 のとき -1/π，p > 2 のとき 0。 -/
theorem part2 (p : ℕ) (hp : 2 ≤ p) :
    (p = 2 → Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 (-1 / π))) ∧
      (2 < p → Tendsto (fun n : ℕ ↦ a n / n ^ p) atTop (𝓝 0)) := by
  sorry

end NyushiMath.OMPU.Y2025.Medicine.Problem01
