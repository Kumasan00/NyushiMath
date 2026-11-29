module

public import Mathlib

/-!
# 2025年度入試 理科 第3問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem03

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- ABCD は ∠ABC = π/6, AB = a, BC = b の平行四辺形。 -/
def IsParallelogram (A B C D : Plane) (a b : ℝ) : Prop :=
  A - B = D - C ∧ ∠ A B C = π / 6 ∧ dist A B = a ∧ dist B C = b

/-- EFGH は長方形で，A, B, C, D はそれぞれ辺 EF, FG, GH, HE（両端を含む）上にある。 -/
def Inscribed (A B C D E F G H : Plane) : Prop :=
  E ≠ F ∧ F ≠ G ∧ F - E = G - H ∧ inner ℝ (F - E) (G - F) = 0 ∧
    A ∈ segment ℝ E F ∧ B ∈ segment ℝ F G ∧ C ∈ segment ℝ G H ∧ D ∈ segment ℝ H E

/-- 長方形 EFGH の面積。 -/
noncomputable def area (E F G : Plane) : ℝ := dist E F * dist F G

/-- (1) ∠BCG = θ のとき S = (b cos θ + a cos(π/6 - θ))(b sin θ + a sin(π/6 - θ))。 -/
theorem part1 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (A B C D E F G H : Plane)
    (hP : IsParallelogram A B C D a b) (hR : Inscribed A B C D E F G H) :
    area E F G =
      (b * cos (∠ B C G) + a * cos (π / 6 - ∠ B C G)) *
        (b * sin (∠ B C G) + a * sin (π / 6 - ∠ B C G)) := by
  sorry

/-- (2) S の最大値は，b ≤ √2 a なら ab/2 + √(a⁴ - a²b² + b⁴)/2，b > √2 a なら ab/2 + √3 b²/4。 -/
theorem part2 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (A B C D : Plane)
    (hP : IsParallelogram A B C D a b) :
    IsGreatest {S | ∃ E F G H, Inscribed A B C D E F G H ∧ area E F G = S}
      (if b ≤ √2 * a then a * b / 2 + √(a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) / 2
        else a * b / 2 + √3 * b ^ 2 / 4) := by
  sorry

end TodaiMath.Y2025.Science.Problem03
