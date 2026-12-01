module

public import Mathlib

/-!
# 正四面体の辺上を動く球面（京都大学 2026年度入試 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Common/TetrahedronSphere/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Common.TetrahedronSphere

open Metric Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- OABC は1辺の長さが1の正四面体（6辺の長さがすべて1）。 -/
def IsRegularTetrahedron (O A B C : Space) : Prop :=
  dist O A = 1 ∧ dist O B = 1 ∧ dist O C = 1 ∧ dist A B = 1 ∧ dist A C = 1 ∧ dist B C = 1

/-- 点 P が辺 OA 上のどこにあっても，P を中心とする半径 r の球面が辺 BC と共有点をもたない。
辺は両端を含む（`segment`）。 -/
def Cond (O A B C : Space) (r : ℝ) : Prop :=
  ∀ P ∈ segment ℝ O A, sphere P r ∩ segment ℝ B C = ∅

/-- r の範囲は 0 < r < √2/2 または 1 < r。 -/
theorem main (O A B C : Space) (h : IsRegularTetrahedron O A B C) (r : ℝ) (hr : 0 < r) :
    Cond O A B C r ↔ r ∈ Set.Ioo 0 (√2 / 2) ∪ Set.Ioi 1 := by
  sorry

end NyushiMath.Kyoto.Y2026.Common.TetrahedronSphere
