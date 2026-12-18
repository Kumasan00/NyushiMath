module

public import Mathlib

/-!
# 神戸大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem04

open MeasureTheory RealInnerProductSpace

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(-4, -1, 0)。 -/
def A : Space := !₂[-4, -1, 0]

/-- 点 B(-3, 0, -1)。 -/
def B : Space := !₂[-3, 0, -1]

/-- 点 P(s, t, -2s + t - 1)。 -/
def P (s t : ℝ) : Space := !₂[s, t, -2 * s + t - 1]

/-- H は点 P から直線 AB に下ろした垂線 PH の足：直線 AB 上にあり，PH ⊥ AB。 -/
def IsH (s t : ℝ) (H : Space) : Prop :=
  H ∈ line[ℝ, A, B] ∧ ⟪P s t - H, B - A⟫ = 0

/-- 三角形 ABP（3 頂点の凸包）の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def area (s t : ℝ) : ℝ := (μHE[2] (convexHull ℝ {A, B, P s t})).toReal

/-- (1) 3 点 A，B，P は一直線上にない。 -/
theorem part1 (s t : ℝ) : ¬ Collinear ℝ {A, B, P s t} := by
  sorry

/-- (2) 点 P から直線 AB に下ろした垂線の足 H は (s - 2, s + 1, -s - 2) である。 -/
theorem part2 (s t : ℝ) (H : Space) : IsH s t H ↔ H = !₂[s - 2, s + 1, -s - 2] := by
  sorry

/-- (3) s，t が変化するとき，三角形 ABP の面積の最小値は 3√2/2 である。 -/
theorem part3 : IsLeast {S | ∃ s t : ℝ, area s t = S} (3 * √2 / 2) := by
  sorry

end NyushiMath.Kobe.Y2025.Science.Problem04
