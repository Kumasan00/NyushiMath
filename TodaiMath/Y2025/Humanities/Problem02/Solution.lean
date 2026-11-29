module

public import Mathlib

/-!
# 2025年度入試 文科 第2問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Humanities.Problem02

open EuclideanGeometry Metric Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- AB = AC = 1, ∠BAC = θ の二等辺三角形 ABC。 -/
def IsoTriangle (A B C : Plane) (θ : ℝ) : Prop := dist A B = 1 ∧ dist A C = 1 ∧ ∠ B A C = θ

/-- A, B, C を中心とする半径 r の円（周と内部）3つを合わせた領域 D_r。 -/
noncomputable def D (A B C : Plane) (r : ℝ) : Set Plane :=
  closedBall A r ∪ closedBall B r ∪ closedBall C r

/-- 辺 AB, AC, BC がすべて D_r に含まれる。 -/
def SidesCovered (A B C : Plane) (r : ℝ) : Prop :=
  segment ℝ A B ⊆ D A B C r ∧ segment ℝ A C ⊆ D A B C r ∧ segment ℝ B C ⊆ D A B C r

/-- 三角形 ABC（周と内部）が D_r に含まれる。 -/
def TriangleCovered (A B C : Plane) (r : ℝ) : Prop := convexHull ℝ {A, B, C} ⊆ D A B C r

/-- (1) ∠BAC = π/3 のとき s = 1/2, t = √3/3。 -/
theorem part1 (A B C : Plane) (h : IsoTriangle A B C (π / 3)) :
    IsLeast {r | 0 < r ∧ SidesCovered A B C r} (1 / 2) ∧
      IsLeast {r | 0 < r ∧ TriangleCovered A B C r} (√3 / 3) := by
  sorry

/-- (2) ∠BAC = 2π/3 のとき s = t = √3/3。 -/
theorem part2 (A B C : Plane) (h : IsoTriangle A B C (2 * π / 3)) :
    IsLeast {r | 0 < r ∧ SidesCovered A B C r} (√3 / 3) ∧
      IsLeast {r | 0 < r ∧ TriangleCovered A B C r} (√3 / 3) := by
  sorry

/-- (3) 一般の θ に対する s と t。
θ ≤ π/3 で s = 1/2，π/3 ≤ θ ≤ π/2 で s = sin(θ/2)，π/2 ≤ θ で s = 1/(2 sin(θ/2))。
θ ≤ π/2 で t = 1/(2 cos(θ/2))，π/2 ≤ θ で t = 1/(2 sin(θ/2))。 -/
theorem part3 (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < π) (A B C : Plane) (h : IsoTriangle A B C θ) :
    IsLeast {r | 0 < r ∧ SidesCovered A B C r}
        (if θ ≤ π / 3 then 1 / 2
          else if θ ≤ π / 2 then sin (θ / 2) else 1 / (2 * sin (θ / 2))) ∧
      IsLeast {r | 0 < r ∧ TriangleCovered A B C r}
        (if θ ≤ π / 2 then 1 / (2 * cos (θ / 2)) else 1 / (2 * sin (θ / 2))) := by
  sorry

end TodaiMath.Y2025.Humanities.Problem02
