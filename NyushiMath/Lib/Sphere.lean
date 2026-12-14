module

public import Mathlib

/-!
# 円・球の方程式

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 円の方程式：中心 (a, b)，半径 r の円は (x - a)² + (y - b)² = r²，円の周および内部は
  (x - a)² + (y - b)² ≤ r²。
- 球の方程式：中心 (a, b, c)，半径 r の球面は (x - a)² + (y - b)² + (z - c)² = r²，球面および
  その内部は (x - a)² + (y - b)² + (z - c)² ≤ r²。

円・球面は `Metric.sphere`，円の周および内部・球面およびその内部は `Metric.closedBall` で書く。
`ℝ × ℝ` の距離は max 距離なので，座標平面・座標空間は `EuclideanSpace ℝ (Fin 2)`・
`EuclideanSpace ℝ (Fin 3)` で書く。Mathlib には中心が原点の形（`EuclideanSpace.sphere_zero_eq`・
`EuclideanSpace.closedBall_zero_eq`）しかない。
-/

@[expose] public section

namespace NyushiMath

/-- 円・球の方程式（一般形）：r ≥ 0 のとき，点 p が中心 c，半径 r の球面上にあることは，
座標の差の2乗の和が r² であることと同値。 -/
theorem mem_sphere_iff_sum {n : Type*} [Fintype n] {c p : EuclideanSpace ℝ n} {r : ℝ}
    (hr : 0 ≤ r) : p ∈ Metric.sphere c r ↔ ∑ i, (p i - c i) ^ 2 = r ^ 2 := by
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

/-- 円の周および内部・球面およびその内部の方程式（一般形）：r ≥ 0 のとき，点 p が中心 c，
半径 r の閉球に属することは，座標の差の2乗の和が r² 以下であることと同値。 -/
theorem mem_closedBall_iff_sum {n : Type*} [Fintype n] {c p : EuclideanSpace ℝ n} {r : ℝ}
    (hr : 0 ≤ r) : p ∈ Metric.closedBall c r ↔ ∑ i, (p i - c i) ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg hr, EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

/-- 円の方程式：r ≥ 0 のとき，点 (x, y) が中心 (a, b)，半径 r の円上にあることは
(x - a)² + (y - b)² = r² と同値。`mem_sphere_iff_sum` で平面の場合。 -/
theorem mem_sphere_iff_fin_two {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_sum hr, Fin.sum_univ_two]

/-- 球の方程式：r ≥ 0 のとき，点 (x, y, z) が中心 (a, b, c)，半径 r の球面上にあることは
(x - a)² + (y - b)² + (z - c)² = r² と同値。`mem_sphere_iff_sum` で空間の場合。 -/
theorem mem_sphere_iff_fin_three {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 + (p 2 - c 2) ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_sum hr, Fin.sum_univ_three]

/-- 原点を中心とする円の方程式：r ≥ 0 のとき，点 (x, y) が原点を中心とする半径 r の円上に
あることは x² + y² = r² と同値。`mem_sphere_iff_fin_two` で中心が原点の場合。 -/
theorem mem_sphere_zero_iff_fin_two {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere 0 r ↔ p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_fin_two hr]
  simp only [PiLp.zero_apply, sub_zero]

/-- 原点を中心とする球の方程式：r ≥ 0 のとき，点 (x, y, z) が原点を中心とする半径 r の球面上に
あることは x² + y² + z² = r² と同値。`mem_sphere_iff_fin_three` で中心が原点の場合。 -/
theorem mem_sphere_zero_iff_fin_three {p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere 0 r ↔ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_fin_three hr]
  simp only [PiLp.zero_apply, sub_zero]

/-- 円の周および内部：r ≥ 0 のとき，点 (x, y) が中心 (a, b)，半径 r の円の周および内部に
あることは (x - a)² + (y - b)² ≤ r² と同値。`mem_closedBall_iff_sum` で平面の場合。 -/
theorem mem_closedBall_iff_fin_two {c p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall_iff_sum hr, Fin.sum_univ_two]

/-- 球面およびその内部：r ≥ 0 のとき，点 (x, y, z) が中心 (a, b, c)，半径 r の球面およびその
内部にあることは (x - a)² + (y - b)² + (z - c)² ≤ r² と同値。`mem_closedBall_iff_sum` で空間の
場合。 -/
theorem mem_closedBall_iff_fin_three {c p : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall c r ↔
      (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 + (p 2 - c 2) ^ 2 ≤ r ^ 2 := by
  rw [mem_closedBall_iff_sum hr, Fin.sum_univ_three]

end NyushiMath
