module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem01

/-- (1) 12⁷⁷ は 84 桁で，最高位の数字は 1。（問題文の log₁₀2 = 0.3010，log₁₀3 = 0.4771 は
近似値で，等式としては偽なので仮定にしない。） -/
theorem part1 :
    (Nat.digits 10 (12 ^ 77)).length = 84 ∧ (Nat.digits 10 (12 ^ 77)).getLast? = some 1 := by
  sorry

/-- (2) 方程式 x³ - 3ax + 1/√2 = 0 が虚数解（虚部が 0 でない複素数の解）をもつのは
a < 1/2 のとき。 -/
theorem part2 (a : ℝ) :
    (∃ z : ℂ, z.im ≠ 0 ∧ z ^ 3 - 3 * a * z + 1 / (√2 : ℝ) = 0) ↔ a < 1 / 2 := by
  sorry


end NyushiMath.Chiba.Y2025.General.Problem01
