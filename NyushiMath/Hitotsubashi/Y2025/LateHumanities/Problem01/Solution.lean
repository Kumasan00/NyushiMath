module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem01

open EuclideanGeometry MeasureTheory Real

/-- (1) 整数 a, b, c が a² + b² = c² を満たすとき，ab は 4 の倍数。 -/
theorem part1 (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 4 ∣ a * b := by
  sorry

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 直角三角形 ABC：3点 A, B, C は一直線上になく，3つの角のいずれかが直角。 -/
def IsRightTriangle (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ (∠ B A C = π / 2 ∨ ∠ C B A = π / 2 ∨ ∠ A C B = π / 2)

/-- 3辺の長さがすべて整数。 -/
def IntSides (A B C : Plane) : Prop :=
  (∃ l : ℤ, dist B C = l) ∧ (∃ m : ℤ, dist C A = m) ∧ (∃ n : ℤ, dist A B = n)

/-- そのうちの1辺の長さが 2025。 -/
def HasSide2025 (A B C : Plane) : Prop :=
  dist B C = 2025 ∨ dist C A = 2025 ∨ dist A B = 2025

/-- 三角形 ABC（周と内部）の面積。 -/
noncomputable def area (A B C : Plane) : ℝ := (volume (convexHull ℝ {A, B, C})).toReal

/-- (2) 3辺の長さがすべて整数で，1辺の長さが 2025 である直角三角形の面積は 162 の倍数。 -/
theorem part2 (A B C : Plane) (hABC : IsRightTriangle A B C) (hint : IntSides A B C)
    (h2025 : HasSide2025 A B C) : ∃ k : ℤ, area A B C = 162 * k := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem01
