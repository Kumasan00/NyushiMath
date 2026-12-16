module

public import Mathlib

/-!
# 北海道大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem04

/-- 方程式 a|z - 1| = |(a - 2)z + a| を満たす複素数 z 全体の集合。 -/
def solutions (a : ℝ) : Set ℂ := {z | a * ‖z - 1‖ = ‖(a - 2) * z + a‖}

/-- (1) a > 0，a ≠ 1 のとき，方程式を満たす z 全体の集合は，実軸上の 0 と a を直径の両端とする
円周（中心 a/2，半径 a/2）。 -/
theorem part1 (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) :
    solutions a = {z : ℂ | ‖z - a / 2‖ = a / 2} := by
  sorry

/-- (2) a > 0 のとき，|z|² = 6 - a と a|z - 1| = |(a - 2)z + a| をともに満たす z が存在する
ような a の範囲は a = 1 または 2 ≤ a ≤ 6。 -/
theorem part2 (a : ℝ) (ha : 0 < a) :
    (∃ z : ℂ, ‖z‖ ^ 2 = 6 - a ∧ z ∈ solutions a) ↔ a = 1 ∨ (2 ≤ a ∧ a ≤ 6) := by
  sorry

end NyushiMath.Hokkaido.Y2025.Science.Problem04
