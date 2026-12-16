module

public import Mathlib

/-!
# 北海道大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Humanities.Problem02

open EuclideanGeometry Real

/-- 条件：整数 a, b, c は 2 ≤ a < b < c ≤ 6 を満たす。 -/
def Admissible (a b c : ℤ) : Prop := 2 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 6

/-- (1) 不等式 a + b > c を満たす (a, b, c) は (2, 3, 4)，(2, 4, 5)，(2, 5, 6)，(3, 4, 5)，
(3, 4, 6)，(3, 5, 6)，(4, 5, 6)。 -/
theorem part1 :
    {(a, b, c) : ℤ × ℤ × ℤ | Admissible a b c ∧ a + b > c} =
      {(2, 3, 4), (2, 4, 5), (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6)} := by
  sorry

/-- (2) 不等式 a² + b² ≥ c² を満たす (a, b, c) は (3, 4, 5)，(4, 5, 6)。 -/
theorem part2 :
    {(a, b, c) : ℤ × ℤ × ℤ | Admissible a b c ∧ a ^ 2 + b ^ 2 ≥ c ^ 2} =
      {(3, 4, 5), (4, 5, 6)} := by
  sorry

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- △ABC：3点 A, B, C は一直線上になく，頂点 A, B, C と向かい合う辺 BC, CA, AB の長さが
それぞれ a, b, c。 -/
def IsTriangle (a b c : ℝ) (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist B C = a ∧ dist C A = b ∧ dist A B = c

/-- 3辺の長さが 3, 4, 5 の △ABC が存在する：C(0, 0)，B(3, 0)，A(0, 4)。 -/
theorem exists_isTriangle_345 : ∃ A B C : Plane, IsTriangle 3 4 5 A B C := by
  sorry

/-- 3辺の長さが 4, 5, 6 の △ABC が存在する：C(0, 0)，B(4, 0)，A(5/8, 15√7/8)。 -/
theorem exists_isTriangle_456 : ∃ A B C : Plane, IsTriangle 4 5 6 A B C := by
  sorry

/-- (3) (2) の答え (a, b, c) = (3, 4, 5)，(4, 5, 6) を代入：(3, 4, 5) のとき cos∠ACB = 0，
(4, 5, 6) のとき cos∠ACB = 1/8。 -/
theorem part3 :
    (∀ A B C : Plane, IsTriangle 3 4 5 A B C → cos (∠ A C B) = 0) ∧
      (∀ A B C : Plane, IsTriangle 4 5 6 A B C → cos (∠ A C B) = 1 / 8) := by
  sorry

end NyushiMath.Hokkaido.Y2025.Humanities.Problem02
