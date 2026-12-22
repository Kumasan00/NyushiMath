module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateScience/Problem04/README.md)

数列は `ℕ → ℝ` で表し，n = 0 の項は使わない（極限は n → ∞ でとるので n = 0 の値によらない）。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateScience.Problem04

open Filter Topology

/-- p(n) = -n + (-1)ⁿ。 -/
def p (n : ℕ) : ℤ := -(n : ℤ) + (-1) ^ n

/-- aₙ = n (3/2)^p(n)。 -/
noncomputable def a (n : ℕ) : ℝ := n * (3 / 2 : ℝ) ^ p n

/-- bₙ = aₙ₊₁ / aₙ。 -/
noncomputable def b (n : ℕ) : ℝ := a (n + 1) / a n

/-- (1) の関数 f(x) = x² r^(-x)（x ≥ 0 で定義）。 -/
noncomputable def f (r x : ℝ) : ℝ := x ^ 2 * r ^ (-x)

/-- (4) Tₙ = Σ_{k=1}^{n} k t^(k-1)。 -/
noncomputable def T (t : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * t ^ (k - 1)

/-- (5) Aₙ = Σ_{k=1}^{n} aₖ。 -/
noncomputable def A (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, a k

/-- (1) r > 1 のとき，x ≥ 0 での f(x) = x² r^(-x) の最大値は M(r) = 4 / (e² (log r)²)。 -/
theorem part1 {r : ℝ} (hr : 1 < r) :
    IsGreatest (f r '' Set.Ici 0) (4 / (Real.exp 2 * Real.log r ^ 2)) := by
  sorry

/-- (2) lim aₙ = 0。 -/
theorem part2 : Tendsto a atTop (𝓝 0) := by
  sorry

/-- (3) lim b₂ₙ = 8/27，lim b₂ₙ₋₁ = 3/2。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ b (2 * n)) atTop (𝓝 (8 / 27)) ∧
      Tendsto (fun n : ℕ ↦ b (2 * n - 1)) atTop (𝓝 (3 / 2)) := by
  sorry

/-- (4) 0 < t < 1 のとき，lim Tₙ = 1 / (1 - t)²。 -/
theorem part4 {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Tendsto (T t) atTop (𝓝 (1 / (1 - t) ^ 2)) := by
  sorry

/-- (5) lim A₂ₙ = lim A₂ₙ₋₁ = 32/5。 -/
theorem part5 :
    Tendsto (fun n : ℕ ↦ A (2 * n)) atTop (𝓝 (32 / 5)) ∧
      Tendsto (fun n : ℕ ↦ A (2 * n - 1)) atTop (𝓝 (32 / 5)) := by
  sorry

end NyushiMath.UEC.Y2025.LateScience.Problem04
