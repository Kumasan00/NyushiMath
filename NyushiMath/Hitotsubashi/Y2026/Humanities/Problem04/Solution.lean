module

public import Mathlib

/-!
# 一橋大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem04

open MeasureTheory Set

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 O(0, 0, 0)。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(6, 0, 0)。 -/
def A : Space := !₂[6, 0, 0]

/-- 点 B(0, 6, 0)。 -/
def B : Space := !₂[0, 6, 0]

/-- 点 C(0, 0, 6)。 -/
def C : Space := !₂[0, 0, 6]

/-- 点 D(0, 2, 6)。 -/
def D : Space := !₂[0, 2, 6]

/-- 点 E(0, 6, 3)。 -/
def E : Space := !₂[0, 6, 3]

/-- 点 F(3, 6, 0)。 -/
def F : Space := !₂[3, 6, 0]

/-- OA, OB, OC を辺にもつ立方体 K（O + s OA→ + t OB→ + u OC→，0 ≤ s, t, u ≤ 1）。 -/
def K : Set Space :=
  {P | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
    P = O + s • (A - O) + t • (B - O) + u • (C - O)}

/-- 3 点 D, E, F を通る平面 α。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {D, E, F}

/-- α による K の切り口：α と K の共通部分。 -/
noncomputable def crossSection : Set Space := (α : Set Space) ∩ K

/-- 切り口を底面とし，O を頂点とする錐体：O と切り口の点を結ぶ線分全体の和集合。 -/
noncomputable def cone : Set Space := ⋃ P ∈ crossSection, segment ℝ O P

/-- 錐体の体積は 285/4。 -/
theorem main : (volume cone).toReal = 285 / 4 := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem04
