module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.Science.Problem04

open Filter

/-- 数列 {aₙ}，{bₙ}，{cₙ} の条件：a₁ = 1，b₁ = 2，c₁ = 3，
a_{n+1} = bₙ + cₙ，b_{n+1} = cₙ + aₙ，c_{n+1} = aₙ + bₙ (n = 1, 2, 3, …)。 -/
def Seq (a b c : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ b 1 = 2 ∧ c 1 = 3 ∧
    ∀ n ≥ 1, a (n + 1) = b n + c n ∧ b (n + 1) = c n + a n ∧ c (n + 1) = a n + b n

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a b c, Seq a b c := by
  sorry

/-- (1) a₂ = 5，b₂ = 4，c₂ = 3。 -/
theorem part1 {a b c : ℕ → ℝ} (h : Seq a b c) : a 2 = 5 ∧ b 2 = 4 ∧ c 2 = 3 := by
  sorry

/-- (2) n ≥ 1 のとき，aₙ - bₙ = (-1)ⁿ，cₙ - bₙ = (-1)ⁿ⁻¹。 -/
theorem part2 {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) :
    a n - b n = (-1) ^ n ∧ c n - b n = (-1) ^ (n - 1) := by
  sorry

/-- (3) n ≥ 1 のとき，bₙ = 2ⁿ。 -/
theorem part3 {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) : b n = 2 ^ n := by
  sorry

/-- (4) n ≥ 1 のとき，aₙ = 2ⁿ + (-1)ⁿ，cₙ = 2ⁿ + (-1)ⁿ⁻¹。 -/
theorem part4 {a b c : ℕ → ℝ} (h : Seq a b c) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ n + (-1) ^ n ∧ c n = 2 ^ n + (-1) ^ (n - 1) := by
  sorry

/-- (5) 無限級数 ∑_{n=1}^∞ aₙ/cₙ は +∞ に発散する（部分和 ∑_{n=1}^N aₙ/cₙ が +∞ に発散する）。 -/
theorem part5 {a b c : ℕ → ℝ} (h : Seq a b c) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, a n / c n) atTop atTop := by
  sorry

end NyushiMath.UEC.Y2025.Science.Problem04
