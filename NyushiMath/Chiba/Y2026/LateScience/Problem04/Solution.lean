module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem04

open Filter Topology

/-- (1) a > 0 のとき，n → ∞ で (aⁿ + a²ⁿ)^(1/n) は，0 < a ≤ 1 なら a に，a > 1 なら a² に
収束する。 -/
theorem part1 (a : ℝ) (ha : 0 < a) :
    (a ≤ 1 → Tendsto (fun n : ℕ ↦ (a ^ n + a ^ (2 * n)) ^ ((1 : ℝ) / n)) atTop (𝓝 a)) ∧
      (1 < a → Tendsto (fun n : ℕ ↦ (a ^ n + a ^ (2 * n)) ^ ((1 : ℝ) / n)) atTop (𝓝 (a ^ 2))) := by
  sorry

/-- aₙ は正の整数 n に対する √(n² + [(n - 1)/6]) の小数部分（[c] は c の整数部分）。 -/
def IsA (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n = Int.fract (√((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋))

/-- 条件を満たす数列 aₙ が存在する。 -/
theorem exists_isA : ∃ a, IsA a :=
  ⟨fun n ↦ Int.fract (√((n : ℝ) ^ 2 + ⌊((n : ℝ) - 1) / 6⌋)), fun _ _ ↦ rfl⟩

/-- (2) n → ∞ のとき aₙ → 1/12。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsA a) : Tendsto a atTop (𝓝 (1 / 12)) := by
  sorry

end NyushiMath.Chiba.Y2026.LateScience.Problem04
