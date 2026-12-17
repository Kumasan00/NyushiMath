module

public import Mathlib
public import NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence.Solution

/-!
# 北海道大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem01/README.md)

(2) の漸化式の変形が文系 第2問 (1) と共通。初項は理系では -8，文系では 4 で，文系ではすべての項が正とされている。
設定と共通部分の証明は `NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem01

open NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence

/-- 数列 {aₙ} の条件：a₁ = -8，a_{n+1}(aₙ + 1) = 2 (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop := a 1 = -8 ∧ Rec a

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  sorry

/-- (1) aₙ ≠ -2 (n = 1, 2, 3, …)。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 1, a n ≠ -2 := by
  sorry

/-- (2) bₙ = 1/(aₙ + 2) とおくと b_{n+1} = (1 - bₙ)/2。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) (b : ℕ → ℝ) (hb : ∀ n ≥ 1, b n = 1 / (a n + 2)) :
    ∀ n ≥ 1, b (n + 1) = (1 - b n) / 2 :=
  Common.ReciprocalSequence.part2 ha.2 (part1 ha) b hb

/-- (3) 一般項は aₙ = (2ⁿ - 6(-1)ⁿ)/(2ⁿ + 3(-1)ⁿ)。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, a n = (2 ^ n - 6 * (-1) ^ n) / (2 ^ n + 3 * (-1) ^ n) := by
  sorry

end NyushiMath.Hokkaido.Y2026.Science.Problem01
