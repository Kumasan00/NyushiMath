module

public import Mathlib

/-!
# 日本医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NMS/Y2026/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.NMS.Y2026.Medicine.Problem02

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(1, 2, 4)。 -/
def A : Space := !₂[1, 2, 4]

/-- 点 B(3, 1, 2)。 -/
def B : Space := !₂[3, 1, 2]

/-- 点 C(-1, 2, 5)。 -/
def C : Space := !₂[-1, 2, 5]

/-- 点 D(2, 4, 1)。 -/
def D : Space := !₂[2, 4, 1]

/-- 3 点 A，B，C を通る平面 π。 -/
noncomputable def π : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 平面 π は点 A を通る（空でない）。 -/
instance : Nonempty π := ⟨A, subset_affineSpan ℝ _ (by simp)⟩

/-- 点 E：平面 π に関して点 D と対称な点。 -/
noncomputable def E : Space := EuclideanGeometry.reflection π D

/-- 点 G：△BCD の重心（OG→ = (OB→ + OC→ + OD→)/3）。 -/
noncomputable def G : Space := (1 / 3 : ℝ) • (B + C + D)

/-- 球面 S：E を中心とし，G を通る球面（半径は EG）。 -/
noncomputable def S : Set Space := Metric.sphere E (dist G E)

/-- 円 K：S と π との交わり。 -/
noncomputable def K : Set Space := S ∩ π

/-- 問3 の対象：K は中心 c，半径 r の円（c は π 上の点，r は正で，K は π 上の点で c からの距離が
r であるもの全体）。 -/
def IsCenterRadius (c : Space) (r : ℝ) : Prop :=
  c ∈ π ∧ 0 < r ∧ K = {P | P ∈ π ∧ dist P c = r}

/-- 3 点 A，B，C は一直線上にない（A，B，C を通る平面はただ1つに定まる）。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  sorry

/-- 問1 平面 π の方程式は x - 2y + 2z - 5 = 0。 -/
theorem part1 : (π : Set Space) = {P | P 0 - 2 * P 1 + 2 * P 2 - 5 = 0} := by
  sorry

/-- 問2 E の座標は (4, 0, 5)。 -/
theorem part2 : E = !₂[4, 0, 5] := by
  sorry

/-- 問3 K の中心は (3, 2, 3)，半径は 3。 -/
theorem part3 (c : Space) (r : ℝ) : IsCenterRadius c r ↔ c = !₂[3, 2, 3] ∧ r = 3 := by
  sorry

/-- 問4 点 P が K 上を動くとき，(d_P)² = GP² の最小値は 12 - 6√2。 -/
theorem part4 : IsLeast ((fun P ↦ dist G P ^ 2) '' K) (12 - 6 * √2) := by
  sorry

end NyushiMath.NMS.Y2026.Medicine.Problem02
