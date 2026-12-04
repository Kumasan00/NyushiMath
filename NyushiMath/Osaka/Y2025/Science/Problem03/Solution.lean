module

public import Mathlib

/-!
# 大阪大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Science.Problem03

open EuclideanGeometry Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 O(0, 0, 0)。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(0, 1, 1)。 -/
def A : Space := !₂[0, 1, 1]

/-- 点 P(x, y, 0)。 -/
def P (x y : ℝ) : Space := !₂[x, y, 0]

/-- 点 P の条件：∠OAP = 30° かつ y ≥ 0。 -/
def Cond (x y : ℝ) : Prop := ∠ O A (P x y) = π / 6 ∧ 0 ≤ y

/-- (x + 1)(y + 1) の最大値は 9/4，最小値は 1 - √6/3。 -/
theorem main :
    IsGreatest ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2}) (9 / 4) ∧
      IsLeast ((fun q : ℝ × ℝ ↦ (q.1 + 1) * (q.2 + 1)) '' {q | Cond q.1 q.2})
        (1 - √6 / 3) := by
  sorry

end NyushiMath.Osaka.Y2025.Science.Problem03
