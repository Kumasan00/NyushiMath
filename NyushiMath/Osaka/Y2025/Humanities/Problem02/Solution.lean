module

public import Mathlib

/-!
# 大阪大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Humanities.Problem02

/-- 数列 {aₙ} の定義：a₁ = 1，a_{n+1} = (2n - 1)/(2n) · aₙ (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ ∀ n ≥ 1, a (n + 1) = (2 * (n : ℝ) - 1) / (2 * n) * a n

/-- (1) 正の整数 k, ℓ に対して
k/(k + ℓ - 1) · a_{k+1} a_ℓ + ℓ/(k + ℓ - 1) · a_k a_{ℓ+1} = a_k a_ℓ。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (k : ℝ) / (k + ℓ - 1) * a (k + 1) * a ℓ + (ℓ : ℝ) / (k + ℓ - 1) * a k * a (ℓ + 1) =
      a k * a ℓ := by
  sorry

/-- (2) 正の整数 m に対して ∑_{k=1}^{m} a_k a_{m-k+1} = 1。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.Icc 1 m, a k * a (m - k + 1) = 1 := by
  sorry

end NyushiMath.Osaka.Y2025.Humanities.Problem02
