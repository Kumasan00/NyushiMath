module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem02

open EuclideanGeometry MeasureTheory Metric Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 P が図形 S 上を動くとき，P を中心とする半径 r の円（内部を含む）が通過してできる図形。 -/
noncomputable def swept (S : Set Plane) (r : ℝ) : Set Plane := ⋃ P ∈ S, closedBall P r

/-! ### (1) 長さ 1 の線分 -/

/-- (1) 長さ 1 の線分 AB 上を P が動くとき，円が通過してできる図形の面積は 2r + πr²。 -/
theorem part1 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1 / 2) (A B : Plane) (hAB : dist A B = 1) :
    (volume (swept (segment ℝ A B) r)).toReal = 2 * r + π * r ^ 2 := by
  sorry

/-! ### (2) 1 辺の長さが 1 の正方形の周 -/

/-- 四角形 ABCD は 1 辺の長さが 1 の正方形：4 辺の長さがすべて 1 で，4 つの角がすべて直角。 -/
def IsUnitSquare (A B C D : Plane) : Prop :=
  dist A B = 1 ∧ dist B C = 1 ∧ dist C D = 1 ∧ dist D A = 1 ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- 正方形 ABCD の周：4 辺 AB，BC，CD，DA の和集合。 -/
def perimeter (A B C D : Plane) : Set Plane :=
  segment ℝ A B ∪ segment ℝ B C ∪ segment ℝ C D ∪ segment ℝ D A

/-- 1 辺の長さが 1 の正方形が存在する。 -/
theorem exists_isUnitSquare : ∃ A B C D : Plane, IsUnitSquare A B C D := by
  sorry

/-- (2) 1 辺の長さが 1 の正方形 ABCD の周上を P が動くとき，円が通過してできる図形の面積は
8r + (π - 4)r²。 -/
theorem part2 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1 / 2) (A B C D : Plane)
    (hsq : IsUnitSquare A B C D) :
    (volume (swept (perimeter A B C D) r)).toReal = 8 * r + (π - 4) * r ^ 2 := by
  sorry

/-! ### (3) 折れ線 ABC -/

/-- 折れ線の条件：AB = BC = 1，∠ABC = 2θ。 -/
def Setting (A B C : Plane) (θ : ℝ) : Prop :=
  dist A B = 1 ∧ dist B C = 1 ∧ ∠ A B C = 2 * θ

/-- 3 点 A，B，C を順に線分で結んでできる折れ線：線分 AB と線分 BC の和集合。 -/
def polyline (A B C : Plane) : Set Plane := segment ℝ A B ∪ segment ℝ B C

/-- π/4 < θ < π/2 のとき，AB = BC = 1，∠ABC = 2θ となる 3 点 A，B，C が存在する。 -/
theorem exists_setting (θ : ℝ) (hθ₁ : π / 4 < θ) (hθ₂ : θ < π / 2) :
    ∃ A B C : Plane, Setting A B C θ := by
  sorry

/-- (3) AB = BC = 1，∠ABC = 2θ（π/4 < θ < π/2）の折れ線 ABC 上を P が動くとき，
円が通過してできる図形の面積は 4r + (3π/2 - θ - 1/tan θ)r²。 -/
theorem part3 (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1 / 2) (θ : ℝ) (hθ₁ : π / 4 < θ)
    (hθ₂ : θ < π / 2) (A B C : Plane) (h : Setting A B C θ) :
    (volume (swept (polyline A B C) r)).toReal =
      4 * r + (3 * π / 2 - θ - 1 / tan θ) * r ^ 2 := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem02
