module

public import Mathlib

/-!
# 平面 LMN が通る定点（京都大学 2025年度入試 理系 第4問 (1)・文系 第5問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Common/PlaneFixedPoint/README.md)

理系 (1) の前半（平面 LMN が一定の点を通ること）だけが文系と共通。(1) の後半（一意性）と (2) は
`NyushiMath.Kyoto.Y2025.Science.Problem04` にある。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- s, t, u は 0 でない実数で，1/s + 2/t + 3/u = 4 を満たす。 -/
def Cond (s t u : ℝ) : Prop :=
  s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ 1 / s + 2 / t + 3 / u = 4

/-- s, t, u が条件を満たす範囲であらゆる値をとるとき，平面 LMN はつねに点 P を通る。
L, M, N は OL = s OA，OM = t OB，ON = u OC を満たす点。 -/
def IsFixedPoint (O A B C P : Space) : Prop :=
  ∀ s t u, Cond s t u → ∀ L M N : Space,
    L -ᵥ O = s • (A -ᵥ O) → M -ᵥ O = t • (B -ᵥ O) → N -ᵥ O = u • (C -ᵥ O) →
      P ∈ affineSpan ℝ {L, M, N}

/-- 理系 (1) 前半・文系：平面 LMN は s, t, u の値に無関係な一定の点を通る。 -/
theorem part1 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) :
    ∃ P, IsFixedPoint O A B C P := by
  sorry

end NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint
