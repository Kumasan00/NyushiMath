module

public import Mathlib

/-!
# 大阪医科薬科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/Medicine/Problem04/README.md)

コインを 12 回投げた結果を `ω : Fin 12 → Bool` で表す。`ω i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2¹² 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.Medicine.Problem04

open Finset

/-- コインを1枚投げたときの得点：表が出れば 1 点，裏が出れば -1 点。 -/
def score (c : Bool) : ℤ := if c then 1 else -1

/-- 1 回目から k 回目までの合計得点 S_k（i + 1 回目が k 回目以前，つまり i < k の回の得点の和）。 -/
def S (k : ℕ) (ω : Fin 12 → Bool) : ℤ := ∑ i with i.val < k, score (ω i)

/-- 事象 E の確率：2¹² 通りの結果 ω（どれも同様に確からしい）のうち E を満たすものの割合。 -/
def prob (E : (Fin 12 → Bool) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 2 ^ 12

/-- (2) (ii) の対象：S₁₂ = 0 であったとき，S₁，S₂，…，S₁₁ がすべて負である条件付き確率。 -/
def condProb : ℚ :=
  prob (fun ω ↦ S 12 ω = 0 ∧ ∀ k ∈ Icc (1 : ℕ) 11, S k ω < 0) / prob (fun ω ↦ S 12 ω = 0)

/-- (1) 正の整数 n について ₂ₙCₙ - ₂ₙCₙ₋₁ = ₂ₙCₙ / (n + 1)。 -/
theorem part1 (n : ℕ) (hn : 0 < n) :
    ((2 * n).choose n : ℚ) - (2 * n).choose (n - 1) = (2 * n).choose n / (n + 1) := by
  sorry

/-- (2) (i) S₁₂ = 0 となる確率は 231/1024。 -/
theorem part2_1 : prob (fun ω ↦ S 12 ω = 0) = 231 / 1024 := by
  sorry

/-- (2) (ii) S₁₂ = 0 であったとき，S₁，S₂，…，S₁₁ がすべて負である確率は 1/22。 -/
theorem part2_2 : condProb = 1 / 22 := by
  sorry

end NyushiMath.OMPU.Y2025.Medicine.Problem04
