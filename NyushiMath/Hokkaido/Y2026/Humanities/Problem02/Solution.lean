module

public import Mathlib
public import NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence.Solution

/-!
# 北海道大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Humanities/Problem02/README.md)

(1) の漸化式の変形が理系 第1問 (2) と共通。初項は文系では 4，理系では -8 である。
設定と共通部分の証明は `NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Humanities.Problem02

open NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence

/-- 数列 {aₙ} の条件：すべての項が正で，a₁ = 4，a_{n+1}(aₙ + 1) = 2 (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop := (∀ n ≥ 1, 0 < a n) ∧ a 1 = 4 ∧ Rec a

/-- 条件を満たす数列（すべての項が正であるものを含めて）が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  sorry

/-- (1) bₙ = 1/(aₙ + 2) とおくと b_{n+1} = (1 - bₙ)/2。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) (b : ℕ → ℝ) (hb : ∀ n ≥ 1, b n = 1 / (a n + 2)) :
    ∀ n ≥ 1, b (n + 1) = (1 - b n) / 2 :=
  -- すべての項が正なので aₙ ≠ -2
  Common.ReciprocalSequence.part2 ha.2.2 (fun n hn h ↦ by linarith [ha.1 n hn]) b hb

/-- (2) 一般項は aₙ = (2ⁿ - 2(-1)ⁿ)/(2ⁿ + (-1)ⁿ)。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, a n = (2 ^ n - 2 * (-1) ^ n) / (2 ^ n + (-1) ^ n) := by
  sorry

end NyushiMath.Hokkaido.Y2026.Humanities.Problem02
