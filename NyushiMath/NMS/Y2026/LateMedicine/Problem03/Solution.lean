module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.LateMedicine.Problem03

open Real Filter Topology

/-- 数列 {Cₙ(x)}（x は実数）の定義：C₀(x) = cos x，Cₙ(x) = Cₙ₋₁(x) cos(x/2ⁿ) (n = 1, 2, 3, …)。 -/
def IsC (C : ℕ → ℝ → ℝ) : Prop :=
  (∀ x, C 0 x = cos x) ∧ ∀ n ≥ 1, ∀ x, C n x = C (n - 1) x * cos (x / 2 ^ n)

/-- 問1 0 以上の整数 n と，どの整数 l についても x ≠ 2ⁿlπ である実数 x に対して，
Cₙ(x) = sin 2x / (2ⁿ⁺¹ sin(x/2ⁿ))。 -/
theorem part1 {C : ℕ → ℝ → ℝ} (hC : IsC C) (n : ℕ) {x : ℝ} (hx : ∀ l : ℤ, x ≠ 2 ^ n * l * π) :
    C n x = sin (2 * x) / (2 ^ (n + 1) * sin (x / 2 ^ n)) := by
  sorry

/-- 問2 n → ∞ のとき ∑_{k=0}^n (1/2ᵏ) tan(π/2ᵏ⁺³) → 8/π - 2。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), 1 / 2 ^ k * tan (π / 2 ^ (k + 3)))
      atTop (𝓝 (8 / π - 2)) := by
  sorry

/-- 問3 n → ∞ のとき ∑_{k=0}^n (1/4ᵏ) tan²(π/2ᵏ⁺³) → 20/3 - 64/π²。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), 1 / 4 ^ k * tan (π / 2 ^ (k + 3)) ^ 2)
      atTop (𝓝 (20 / 3 - 64 / π ^ 2)) := by
  sorry

end NyushiMath.NMS.Y2026.LateMedicine.Problem03
