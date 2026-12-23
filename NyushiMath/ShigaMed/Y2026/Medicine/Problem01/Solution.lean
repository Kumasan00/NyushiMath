module

public import Mathlib

/-!
# 滋賀医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2026.Medicine.Problem01

open MeasureTheory

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 問題の設定：A，B，C は三角形の頂点（同一直線上にない）で，AB < AC，BC = 3，
△ABC の面積は 2√2，辺 BC の中点 M について AM = √17/2。 -/
def Setting (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist A B < dist A C ∧ dist B C = 3 ∧
    (volume (convexHull ℝ {A, B, C})).toReal = 2 * √2 ∧
    dist A (midpoint ℝ B C) = √17 / 2

/-- 頂点 P から向かい合う辺 QR またはその延長に下ろした垂線（P を通り QR に垂直な直線）。 -/
def perpendicular (P Q R : Plane) : Set Plane := {X | inner ℝ (X - P) (R - Q) = 0}

/-- H は △ABC の垂心：3つの頂点から向かい合う辺またはその延長に下ろした垂線が交わる点。 -/
def IsOrthocenter (A B C H : Plane) : Prop :=
  H ∈ perpendicular A B C ∧ H ∈ perpendicular B C A ∧ H ∈ perpendicular C A B

/-- 設定を満たす三角形 ABC は存在する。 -/
theorem exists_setting : ∃ A B C, Setting A B C := by
  sorry

/-- (1) AB→ · AC→ = 2。 -/
theorem part1 {A B C : Plane} (h : Setting A B C) : inner ℝ (B - A) (C - A) = 2 := by
  sorry

/-- (2) AB = 2，AC = 3。 -/
theorem part2 {A B C : Plane} (h : Setting A B C) : dist A B = 2 ∧ dist A C = 3 := by
  sorry

/-- (3) H が △ABC の垂心であることは AH→ = (7/16)AB→ + (1/8)AC→ と同値
（垂心はただ1つ存在し，この式で表される）。 -/
theorem part3 {A B C : Plane} (h : Setting A B C) (H : Plane) :
    IsOrthocenter A B C H ↔ H - A = (7 / 16 : ℝ) • (B - A) + (1 / 8 : ℝ) • (C - A) := by
  sorry

end NyushiMath.ShigaMed.Y2026.Medicine.Problem01
