module

public import Mathlib

/-!
# 東京理科大学 2025年度入試 理学部第一部 数学科・応用数学科指定 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/Math/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.Math.Problem01

open Filter Topology

/-- 条件 0 < x ≤ n/2，0 < y ≤ n/2，n/2 ≤ x + y < n をすべてみたす格子点 (x, y) 全体。 -/
def points (n : ℕ) : Set (ℤ × ℤ) :=
  {p | (0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ n / 2) ∧ (0 < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ n / 2) ∧
    ((n : ℝ) / 2 ≤ p.1 + p.2 ∧ (p.1 + p.2 : ℝ) < n)}

/-- 条件をすべてみたす格子点の個数 A_n。 -/
noncomputable def A (n : ℕ) : ℕ := (points n).ncard

/-- (1) A_5 = 3，A_6 = 7，A_7 = 6。 -/
theorem part1 : A 5 = 3 ∧ A 6 = 7 ∧ A 7 = 6 := by
  sorry

/-- (2) 自然数 n に対して A_{2n+1} = n(n + 1)/2，2 以上の自然数 n に対して
A_{2n} = (n + 4)(n - 1)/2。 -/
theorem part2 :
    (∀ n : ℕ, 1 ≤ n → (A (2 * n + 1) : ℝ) = n * (n + 1) / 2) ∧
      ∀ n : ℕ, 2 ≤ n → (A (2 * n) : ℝ) = (n + 4) * (n - 1) / 2 := by
  sorry

/-- (3) 自然数 m に対して，1/A_{2n+1} の n = 1 から m までの和は 2m/(m + 1)。 -/
theorem part3 {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, 1 / (A (2 * n + 1) : ℝ) = 2 * m / (m + 1) := by
  sorry

/-- (4) 1/A_{2n} の n = 2 から m までの和は，m → ∞ のとき 137/150 に収束する。 -/
theorem part4 :
    Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 2 m, 1 / (A (2 * n) : ℝ)) atTop (𝓝 (137 / 150)) := by
  sorry

/-- (5) log(A_{4m+1}/A_{2n+1}) の n = m から 2m までの和の 1/m 倍は，m → ∞ のとき
2 - 2 log 2 に収束する。 -/
theorem part5 :
    Tendsto (fun m : ℕ ↦ 1 / (m : ℝ) *
      ∑ n ∈ Finset.Icc m (2 * m), Real.log ((A (4 * m + 1) : ℝ) / A (2 * n + 1)))
      atTop (𝓝 (2 - 2 * Real.log 2)) := by
  sorry

end NyushiMath.TUS.Y2025.Math.Problem01
