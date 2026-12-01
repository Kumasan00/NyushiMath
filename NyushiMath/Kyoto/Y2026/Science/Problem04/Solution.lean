module

public import Mathlib

/-!
# 京都大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Science.Problem04

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 1辺の長さが a の正三角形 ABC（三角形なので a > 0）。 -/
def IsEquilateral (A B C : Plane) (a : ℝ) : Prop :=
  0 < a ∧ dist A B = a ∧ dist B C = a ∧ dist C A = a

/-- 1辺の長さが1の正方形 PQRS：4辺の長さがすべて1で，4つの角がすべて直角。 -/
def IsUnitSquare (P Q R S : Plane) : Prop :=
  dist P Q = 1 ∧ dist Q R = 1 ∧ dist R S = 1 ∧ dist S P = 1 ∧
    ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 ∧ ∠ Q R S = π / 2 ∧ ∠ R S P = π / 2

/-- 条件 (∗)：1辺の長さが1の正方形であって，4つの頂点がすべて三角形 ABC の内部または辺上
（凸包）にあるものが存在する。 -/
def Cond (A B C : Plane) : Prop :=
  ∃ P Q R S, IsUnitSquare P Q R S ∧ {P, Q, R, S} ⊆ convexHull ℝ {A, B, C}

/-- 条件 (∗) を満たす正三角形の1辺の長さの最小値は 1 + 2√3/3 である。 -/
theorem main :
    IsLeast {a | ∃ A B C, IsEquilateral A B C a ∧ Cond A B C} (1 + 2 * √3 / 3) := by
  sorry

end NyushiMath.Kyoto.Y2026.Science.Problem04
