module

public import Mathlib

/-!
# 九州大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem01

open EuclideanGeometry MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O(0, 0)，A(4, 0)，B(0, 3)。 -/
noncomputable def O : Plane := !₂[0, 0]
@[inherit_doc O] noncomputable def A : Plane := !₂[4, 0]
@[inherit_doc O] noncomputable def B : Plane := !₂[0, 3]

/-- x 軸：点 (0, 0) と (1, 0) を通る直線。 -/
noncomputable def xAxis : AffineSubspace ℝ Plane := line[ℝ, !₂[0, 0], !₂[1, 0]]

/-- y 軸：点 (0, 0) と (0, 1) を通る直線。 -/
noncomputable def yAxis : AffineSubspace ℝ Plane := line[ℝ, !₂[0, 0], !₂[0, 1]]

/-- 円 C₁ の条件：直線 AB と x 軸および y 軸に接し，中心は直線 AB に関して点 O と反対側にある。 -/
def IsC₁ (C₁ : Sphere Plane) : Prop :=
  C₁.IsTangent line[ℝ, A, B] ∧ C₁.IsTangent xAxis ∧ C₁.IsTangent yAxis ∧
    line[ℝ, A, B].SOppSide O C₁.center

/-- 条件を満たす円 C₁ が存在する（中心 (6, 6)，半径 6 の円）。 -/
theorem exists_isC₁ : ∃ C₁ : Sphere Plane, IsC₁ C₁ := by
  sorry

/-- 円 C₁ と直線 AB との接点 P が存在する。 -/
theorem exists_P {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) : ∃ P, C₁.IsTangentAt P line[ℝ, A, B] :=
  hC₁.1

/-- 円 C₁ 上に PQ = 12 となる点 Q が存在する（PQ は直径）。 -/
theorem exists_Q {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P : Plane}
    (hP : C₁.IsTangentAt P line[ℝ, A, B]) : ∃ Q ∈ C₁, dist P Q = 12 := by
  sorry

/-- 放物線 C₂: y = a(x - s)² + t。 -/
def C₂ (a s t : ℝ) : Set Plane := {X | X 1 = a * (X 0 - s) ^ 2 + t}

/-- 円 C₁ と放物線 C₂ で囲まれた領域：平面から C₁ と C₂ を除いた集合の連結成分のうち，有界なもの全体。
境界は含めない（面積は変わらない）。 -/
def parts (C₁ : Sphere Plane) (a s t : ℝ) : Set (Set Plane) :=
  {U | (∃ p ∈ ((C₁ : Set Plane) ∪ C₂ a s t)ᶜ,
      U = connectedComponentIn ((C₁ : Set Plane) ∪ C₂ a s t)ᶜ p) ∧ Bornology.IsBounded U}

/-- 放物線 C₂（s，t は Q の x 座標，y 座標）が点 P を通るような定数 a が存在する。 -/
theorem exists_a {C₁ : Sphere Plane} (hC₁ : IsC₁ C₁) {P Q : Plane}
    (hP : C₁.IsTangentAt P line[ℝ, A, B]) (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) :
    ∃ a, P ∈ C₂ a (Q 0) (Q 1) := by
  sorry

/-- (1) 円 C₁ の方程式は (x - 6)² + (y - 6)² = 36。 -/
theorem part1 (C₁ : Sphere Plane) (hC₁ : IsC₁ C₁) :
    (C₁ : Set Plane) = {X | (X 0 - 6) ^ 2 + (X 1 - 6) ^ 2 = 36} := by
  sorry

/-- (2) 円 C₁ と直線 AB との接点は P(12/5, 6/5)。 -/
theorem part2 (C₁ : Sphere Plane) (hC₁ : IsC₁ C₁) (P : Plane)
    (hP : C₁.IsTangentAt P line[ℝ, A, B]) : P = !₂[12 / 5, 6 / 5] := by
  sorry

/-- (3) 円 C₁ 上の PQ = 12 となる点は Q(48/5, 54/5)。 -/
theorem part3 (C₁ : Sphere Plane) (hC₁ : IsC₁ C₁) (P Q : Plane)
    (hP : C₁.IsTangentAt P line[ℝ, A, B]) (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) :
    Q = !₂[48 / 5, 54 / 5] := by
  sorry

/-- (4) a = -5/27 であり，円 C₁ と放物線 C₂ で囲まれた領域の面積は 18π - 288/25（小さい方）と
18π + 288/25（大きい方）。 -/
theorem part4 (C₁ : Sphere Plane) (hC₁ : IsC₁ C₁) (P Q : Plane)
    (hP : C₁.IsTangentAt P line[ℝ, A, B]) (hQ : Q ∈ C₁) (hPQ : dist P Q = 12) (a : ℝ)
    (ha : P ∈ C₂ a (Q 0) (Q 1)) :
    a = -5 / 27 ∧
      (fun U ↦ (volume U).toReal) '' parts C₁ a (Q 0) (Q 1) =
        {18 * π - 288 / 25, 18 * π + 288 / 25} := by
  sorry

end NyushiMath.Kyushu.Y2026.LateScience.Problem01
