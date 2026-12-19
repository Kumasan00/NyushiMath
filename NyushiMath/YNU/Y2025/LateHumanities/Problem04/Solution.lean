module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateHumanities.Problem04

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 四角形 ABCD が長方形：隣り合う頂点は相異なり，4つの角がすべて直角。 -/
def IsRectangle (A B C D : Plane) : Prop :=
  A ≠ B ∧ B ≠ C ∧ C ≠ D ∧ D ≠ A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- 問題の設定：長方形 ABCD で，辺 AB，辺 BC の長さはそれぞれ 4，3。 -/
def Setting (A B C D : Plane) : Prop :=
  IsRectangle A B C D ∧ dist A B = 4 ∧ dist B C = 3

/-- 設定をみたす長方形 ABCD が存在する。 -/
theorem exists_setting : ∃ A B C D : Plane, Setting A B C D := by
  sorry

/-- (1) P が D に一致するときの θ = ∠APB を θ₁，P が辺 CD の中点に一致するときの θ を θ₂ と
すると，sin θ₁ = 4/5，sin θ₂ = 12/13。 -/
theorem part1 {A B C D : Plane} (h : Setting A B C D) :
    sin (∠ A D B) = 4 / 5 ∧ sin (∠ A (midpoint ℝ C D) B) = 12 / 13 := by
  sorry

/-- (2) 辺 CD 上の点 P に対し，θ = ∠APB とすると AP² + BP² = 16 + 24 cos θ / sin θ。 -/
theorem part2 {A B C D : Plane} (h : Setting A B C D) {P : Plane} (hP : P ∈ segment ℝ C D) :
    dist A P ^ 2 + dist B P ^ 2 = 16 + 24 * cos (∠ A P B) / sin (∠ A P B) := by
  sorry

/-- (3) P が辺 CD 上を動くとき，1/AP² + 1/BP² の最大値は 1/18 + √13/36。 -/
theorem part3 {A B C D : Plane} (h : Setting A B C D) :
    IsGreatest ((fun P ↦ 1 / dist A P ^ 2 + 1 / dist B P ^ 2) '' segment ℝ C D)
      (1 / 18 + √13 / 36) := by
  sorry

end NyushiMath.YNU.Y2025.LateHumanities.Problem04
