module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 理工学系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem04

open Real Filter Topology

/-- 数列 {aₙ} の定義：a₁ = a₂ = 1，a_{n+2} = a_{n+1} + aₙ (n = 1, 2, 3, …)。 -/
def SeqA (a : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ a 2 = 1 ∧ ∀ n ≥ 1, a (n + 2) = a (n + 1) + a n

/-- 数列 {bₙ} の定義：tan bₙ = 1/aₙ，ただし 0 < bₙ < π/2 (n = 1, 2, 3, …)。 -/
def SeqB (a b : ℕ → ℝ) : Prop :=
  ∀ n ≥ 1, tan (b n) = 1 / a n ∧ 0 < b n ∧ b n < π / 2

/-- (1) n ≥ 2 に対して a_{n+1} a_{n-1} - aₙ² = (-1)ⁿ。 -/
theorem part1 (a : ℕ → ℝ) (ha : SeqA a) :
    ∀ n ≥ 2, a (n + 1) * a (n - 1) - a n ^ 2 = (-1) ^ n := by
  sorry

/-- (2) m ≥ 1 に対して a_{2m} tan(b_{2m+1} + b_{2m+2}) = 1。 -/
theorem part2 (a b : ℕ → ℝ) (ha : SeqA a) (hb : SeqB a b) :
    ∀ m ≥ 1, a (2 * m) * tan (b (2 * m + 1) + b (2 * m + 2)) = 1 := by
  sorry

/-- (3) 無限級数 ∑_{m=0}^∞ b_{2m+1} は π/2 に収束する。 -/
theorem part3 (a b : ℕ → ℝ) (ha : SeqA a) (hb : SeqB a b) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range (N + 1), b (2 * m + 1)) atTop (𝓝 (π / 2)) := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem04
