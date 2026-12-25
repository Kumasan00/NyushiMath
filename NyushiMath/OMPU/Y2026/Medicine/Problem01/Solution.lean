module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/Medicine/Problem01/README.md)

同じ色の球も区別し，袋に入っている n 個の球を `b : Fin n` で表す。試行を n 回繰り返した結果を
`ω : Fin n → Fin n` で表す（`ω i` は i + 1 回目に取り出した球）。取り出した球は袋に戻すので，
nⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.Medicine.Problem01

open Finset Filter Topology

/-- 球 b が赤球である：n 個の球 0, 1, …, n - 1 のうち，赤球は 0 の 1 個で，残りの n - 1 個は白球。 -/
def IsRed {n : ℕ} (b : Fin n) : Prop := (b : ℕ) = 0

instance {n : ℕ} (b : Fin n) : Decidable (IsRed b) := inferInstanceAs (Decidable ((b : ℕ) = 0))

/-- 事象 E の確率：試行を n 回繰り返した結果の nⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin n) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / n ^ n

/-- p_n：n 回の試行で赤球を少なくとも 1 回取り出す確率。 -/
def p (n : ℕ) : ℚ := prob n fun ω ↦ ∃ i, IsRed (ω i)

/-- (1) p₄ = 175/256。 -/
theorem part1 : p 4 = 175 / 256 := by
  sorry

/-- (2) 1 以上の整数 n について p_n = 1 - ((n - 1)/n)ⁿ。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : p n = 1 - (((n : ℚ) - 1) / n) ^ n := by
  sorry

/-- (3) n → ∞ のとき p_n → 1 - 1/e。 -/
theorem part3 : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 (1 - 1 / Real.exp 1)) := by
  sorry

end NyushiMath.OMPU.Y2026.Medicine.Problem01
