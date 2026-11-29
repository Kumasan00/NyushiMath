module

public import Mathlib

/-!
# 格子点から選ぶ三角形（2026年度入試 理科・文科 第2問）

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Common/LatticeTriangles/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2026.Common.LatticeTriangles

/-- 3n 個の格子点の集合 {(x, y) | 1 ≤ x ≤ 3, 1 ≤ y ≤ n}。 -/
def grid (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc 1 3 ×ˢ Finset.Icc 1 (n : ℤ)

/-- 選んだ3点が三角形の3頂点となる（座標平面上で同一直線上にない）。 -/
def IsTriangle (s : Finset (ℤ × ℤ)) : Prop :=
  ¬ Collinear ℝ (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ) '' (s : Set (ℤ × ℤ)))

open scoped Classical in
/-- 相異なる3点を等確率で選ぶとき，三角形の3頂点となる確率 p_n。 -/
noncomputable def p (n : ℕ) : ℚ :=
  (((grid n).powersetCard 3).filter IsTriangle).card / ((grid n).powersetCard 3).card

/-- (1) p₅ = 412/455。 -/
theorem part1 : p 5 = 412 / 455 := by
  sorry

/-- (2) m ≥ 2 のとき p_{2m} = m(16m - 7)/((6m - 1)(3m - 1))。 -/
theorem part2 (m : ℕ) (hm : 2 ≤ m) :
    p (2 * m) = m * (16 * m - 7) / ((6 * m - 1) * (3 * m - 1)) := by
  sorry

end TodaiMath.Y2026.Common.LatticeTriangles
