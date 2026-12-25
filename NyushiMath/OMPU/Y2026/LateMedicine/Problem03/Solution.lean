module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.LateMedicine.Problem03

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 O(0, 0, 0)。 -/
noncomputable def O : Space := !₂[0, 0, 0]

/-- 点 A(2, 0, 0)。 -/
noncomputable def A : Space := !₂[2, 0, 0]

/-- 点 B(0, 2, 0)。 -/
noncomputable def B : Space := !₂[0, 2, 0]

/-- 点 C(2, 2, 4)。 -/
noncomputable def C : Space := !₂[2, 2, 4]

/-- (1) の D：原点 O から平面 ABC に下ろした垂線 OD の足。D は平面 ABC 上にあり，OD は平面 ABC に
垂直（平面 ABC 上のどの点 X についても OD→ · DX→ = 0）。 -/
def IsD (D : Space) : Prop :=
  D ∈ affineSpan ℝ {A, B, C} ∧ ∀ X ∈ affineSpan ℝ {A, B, C}, inner ℝ (D - O) (X - D) = 0

/-- 四面体 OABC の4つの面：三角形 OAB，OBC，OCA，ABC（3頂点の凸包）。 -/
noncomputable def faces : Set (Set Space) :=
  {convexHull ℝ {O, A, B}, convexHull ℝ {O, B, C}, convexHull ℝ {O, C, A}, convexHull ℝ {A, B, C}}

/-- 球面 S が面 K に接する：K を含む平面と S の共有点がただ1つで，それが K 上にある。 -/
def Touches (S K : Set Space) : Prop := ∃ P ∈ K, (affineSpan ℝ K : Set Space) ∩ S = {P}

/-- 中心 I，半径 r の球が四面体 OABC に内接する：4つの面のそれぞれに，その面上の点で接する。 -/
def IsInscribed (I : Space) (r : ℝ) : Prop := ∀ K ∈ faces, Touches (Metric.sphere I r) K

/-- (1) 点 D の座標は (8/9, 8/9, -4/9)。 -/
theorem part1 (D : Space) : IsD D ↔ D = !₂[8 / 9, 8 / 9, -4 / 9] := by
  sorry

/-- (2) 四面体 OABC に内接する球の半径は 2√5 - 4。 -/
theorem part2 (r : ℝ) : (∃ I, IsInscribed I r) ↔ r = 2 * √5 - 4 := by
  sorry

end NyushiMath.OMPU.Y2026.LateMedicine.Problem03
