module

public import Mathlib

/-!
# 平面 LMN が通る定点（京都大学 2025年度入試 理系 第4問 (1)・文系 第5問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Common/PlaneFixedPoint/README.md)

理系 (1) の前半（平面 LMN が一定の点を通ること）だけが文系と共通。(1) の後半（一意性）と (2) は
`NyushiMath.Kyoto.Y2025.Science.Problem04` にある。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- s, t, u は 0 でない実数で，1/s + 2/t + 3/u = 4 を満たす。 -/
def Cond (s t u : ℝ) : Prop :=
  s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ 1 / s + 2 / t + 3 / u = 4

/-- s, t, u が条件を満たす範囲であらゆる値をとるとき，平面 LMN はつねに点 P を通る。
L, M, N は OL = s OA，OM = t OB，ON = u OC を満たす点。 -/
def IsFixedPoint (O A B C P : Space) : Prop :=
  ∀ s t u, Cond s t u → ∀ L M N : Space,
    L -ᵥ O = s • (A -ᵥ O) → M -ᵥ O = t • (B -ᵥ O) → N -ᵥ O = u • (C -ᵥ O) →
      P ∈ affineSpan ℝ {L, M, N}

/-- OX = a OL + b OM + c ON，a + b + c = 1 ならば，点 X は平面 LMN 上にある。 -/
theorem mem_affineSpan_of_vsub_eq {O L M N X : Space} {a b c : ℝ} (habc : a + b + c = 1)
    (hX : X -ᵥ O = a • (L -ᵥ O) + b • (M -ᵥ O) + c • (N -ᵥ O)) :
    X ∈ affineSpan ℝ {L, M, N} := by
  have ha : a = 1 - b - c := by linarith
  subst ha
  have hX' : X = (b • (M -ᵥ L) + c • (N -ᵥ L)) +ᵥ L := by
    simp only [vsub_eq_sub, vadd_eq_add] at hX ⊢
    linear_combination (norm := module) hX
  rw [hX']
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan]
  exact add_mem (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
    (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))

/-- OP = (1/4)OA + (1/2)OB + (3/4)OC とおくと，OP = (1/(4s))OL + (1/(2t))OM + (3/(4u))ON で，
係数の和は (1/s + 2/t + 3/u)/4 = 1 なので，P は平面 LMN 上にある。 -/
theorem isFixedPoint_explicit (O A B C : Space) :
    IsFixedPoint O A B C
      (((1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) + (3 / 4 : ℝ) • (C -ᵥ O)) +ᵥ O) := by
  intro s t u ⟨hs, ht, hu, h4⟩ L M N hL hM hN
  refine mem_affineSpan_of_vsub_eq (O := O) (a := (1 / s) / 4) (b := (2 / t) / 4)
    (c := (3 / u) / 4) (by rw [← add_div, ← add_div, h4]; norm_num) ?_
  have e₁ : 1 / s / 4 * s = 1 / 4 := by field_simp
  have e₂ : 2 / t / 4 * t = 1 / 2 := by field_simp; norm_num
  have e₃ : 3 / u / 4 * u = 3 / 4 := by field_simp
  rw [hL, hM, hN, smul_smul, smul_smul, smul_smul, vadd_vsub, e₁, e₂, e₃]

/-- 理系 (1) 前半・文系：平面 LMN は s, t, u の値に無関係な一定の点を通る。 -/
theorem part1 (O A B C : Space) (_h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) :
    ∃ P, IsFixedPoint O A B C P :=
  ⟨_, isFixedPoint_explicit O A B C⟩

end NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint
