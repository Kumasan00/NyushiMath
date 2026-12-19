module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem04

open Real Filter Topology

/-- 数列 {aₙ}，{bₙ} の条件：(i) a₀ = 2cos θ，b₀ = 2sin θ，(ii) a_{n+1} = √(aₙ + 2)，
(iii) a_{n+1} b_{n+1} = bₙ（(ii)，(iii) は添字を 1 ずらして n ≥ 0 で書く）。 -/
def IsSeq (θ : ℝ) (a b : ℕ → ℝ) : Prop :=
  (a 0 = 2 * cos θ ∧ b 0 = 2 * sin θ) ∧
    (∀ n, a (n + 1) = √(a n + 2)) ∧
    ∀ n, a (n + 1) * b (n + 1) = b n

/-- 0 < θ < π/2 のとき，条件 (i)，(ii)，(iii) を満たす数列 {aₙ}，{bₙ} が存在する。 -/
theorem exists_isSeq {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) : ∃ a b, IsSeq θ a b := by
  sorry

/-- (1) a₁ = 2cos(θ/2)，b₁ = 2sin(θ/2)，a₂ = 2cos(θ/4)，b₂ = 2sin(θ/4)。 -/
theorem part1 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {a b : ℕ → ℝ} (h : IsSeq θ a b) :
    a 1 = 2 * cos (θ / 2) ∧ b 1 = 2 * sin (θ / 2) ∧
      a 2 = 2 * cos (θ / 4) ∧ b 2 = 2 * sin (θ / 4) := by
  sorry

/-- (2) n = 1, 2, … に対して aₙ = 2cos(θ/2ⁿ)，bₙ = 2sin(θ/2ⁿ)。 -/
theorem part2 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {a b : ℕ → ℝ} (h : IsSeq θ a b)
    {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 * cos (θ / 2 ^ n) ∧ b n = 2 * sin (θ / 2 ^ n) := by
  sorry

/-- (3) a₁a₂⋯aₙ/2ⁿ は n → ∞ で sin θ/θ に収束する。 -/
theorem part3 {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < π / 2) {a b : ℕ → ℝ} (h : IsSeq θ a b) :
    Tendsto (fun n ↦ (∏ i ∈ Finset.Icc 1 n, a i) / 2 ^ n) atTop (𝓝 (sin θ / θ)) := by
  sorry

end NyushiMath.YNU.Y2026.LateScience.Problem04
