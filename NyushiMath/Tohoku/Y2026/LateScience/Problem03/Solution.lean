module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateScience.Problem03

open Filter Topology Real

/-- 条件：0 ≤ a < 2π，0 ≤ b < 2π で，x → 0 のとき (sin(a + x) + cos(b + x))/x が正の整数に
収束する。 -/
def Cond (a b : ℝ) : Prop :=
  a ∈ Set.Ico 0 (2 * π) ∧ b ∈ Set.Ico 0 (2 * π) ∧
    ∃ n : ℕ, 0 < n ∧
      Tendsto (fun x ↦ (sin (a + x) + cos (b + x)) / x) (𝓝[≠] 0) (𝓝 (n : ℝ))

/-- 条件を満たす (a, b) は (0, 3π/2)，(π/3, 7π/6)，(5π/3, 11π/6) の3組。 -/
theorem main :
    {p : ℝ × ℝ | Cond p.1 p.2} =
      {(0, 3 * π / 2), (π / 3, 7 * π / 6), (5 * π / 3, 11 * π / 6)} := by
  sorry

end NyushiMath.Tohoku.Y2026.LateScience.Problem03
