module

public import Mathlib
public import NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint.Solution

/-!
# 京都大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem04/README.md)

(1) の前半は文系 第5問と共通。設定と証明は `NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint` にある。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem04

open NyushiMath.Kyoto.Y2025.Common.PlaneFixedPoint MeasureTheory

/-- 4点 P, Q, R, S を頂点とする四面体の体積。 -/
noncomputable def tetraVolume (P Q R S : Space) : ℝ :=
  (volume (convexHull ℝ ({P, Q, R, S} : Set Space))).toReal

/-- O, A, B, C が同一平面上にないとき，OA, OB, OC は1次独立：
x OA + y OB + z OC = 0 ならば x = y = z = 0。 -/
theorem eq_zero_of_not_coplanar {O A B C : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    {x y z : ℝ} (hxyz : x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hr : Set.range ![O, A, B, C] = {O, A, B, C} := by
    ext
    simp [Matrix.range_cons, Matrix.range_empty]
    tauto
  have hind : AffineIndependent ℝ ![O, A, B, C] := by
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ (n := 3) (by simp), hr]
    by_contra hlt
    exact h (coplanar_iff_finrank_le_two.2 (by omega))
  rw [affineIndependent_iff_of_fintype] at hind
  have hsum : ∑ i, ![-(x + y + z), x, y, z] i = 0 := by
    simp [Fin.sum_univ_four]
    ring
  have hw := hind _ hsum (by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum O,
      Finset.weightedVSubOfPoint_apply]
    simpa [Fin.sum_univ_four] using hxyz)
  exact ⟨hw 1, hw 2, hw 3⟩

/-- O, A, B, C が同一平面上にないとき，OX を OA, OB, OC で表す係数はただ一通り。 -/
theorem coeff_unique {O A B C : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    {x y z x' y' z' : ℝ}
    (he : x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) =
      x' • (A -ᵥ O) + y' • (B -ᵥ O) + z' • (C -ᵥ O)) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_not_coplanar h (x := x - x') (y := y - y') (z := z - z')
    (by linear_combination (norm := module) he)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- 点 X が平面 LMN 上にあれば，OX = x OA + y OB + z OC と表せて x/s + y/t + z/u = 1
（模範解答の ① の必要性）。 -/
theorem exists_coeff_of_mem_affineSpan {O A B C L M N X : Space} {s t u : ℝ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hL : L -ᵥ O = s • (A -ᵥ O))
    (hM : M -ᵥ O = t • (B -ᵥ O)) (hN : N -ᵥ O = u • (C -ᵥ O))
    (hX : X ∈ affineSpan ℝ {L, M, N}) :
    ∃ x y z : ℝ, X -ᵥ O = x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) ∧
      x / s + y / t + z / u = 1 := by
  have hr : Set.range ![L, M, N] = {L, M, N} := by
    ext
    simp [Matrix.range_cons, Matrix.range_empty]
    tauto
  rw [← hr] at hX
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hX
  refine ⟨w 0 * s, w 1 * t, w 2 * u, ?_, ?_⟩
  · rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw O, vadd_vsub,
      Finset.weightedVSubOfPoint_apply]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hL, hM, hN, smul_smul]
  · rw [Fin.sum_univ_three] at hw
    field_simp
    linarith

/-- 平面 LMN がつねに P を通るならば，(s, t, u) = (1, 1, 3), (2, 1, 2), (1, 2, 3/2) の
3組を考えて，OP = (1/4)OA + (1/2)OB + (3/4)OC。 -/
theorem vsub_eq_of_isFixedPoint {O A B C P : Space}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) (hP : IsFixedPoint O A B C P) :
    P -ᵥ O = (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) + (3 / 4 : ℝ) • (C -ᵥ O) := by
  have key : ∀ s t u : ℝ, Cond s t u → ∃ x y z : ℝ,
      P -ᵥ O = x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) ∧ x / s + y / t + z / u = 1 :=
    fun s t u hc ↦ exists_coeff_of_mem_affineSpan hc.1 hc.2.1 hc.2.2.1 (vadd_vsub _ _)
      (vadd_vsub _ _) (vadd_vsub _ _)
      (hP s t u hc _ _ _ (vadd_vsub _ _) (vadd_vsub _ _) (vadd_vsub _ _))
  obtain ⟨x, y, z, hx, h₁⟩ := key 1 1 3 (by norm_num [Cond])
  obtain ⟨x', y', z', hx', h₂⟩ := key 2 1 2 (by norm_num [Cond])
  obtain ⟨x'', y'', z'', hx'', h₃⟩ := key 1 2 (3 / 2) (by norm_num [Cond])
  obtain ⟨rfl, rfl, rfl⟩ := coeff_unique h (hx.symm.trans hx')
  obtain ⟨rfl, rfl, rfl⟩ := coeff_unique h (hx.symm.trans hx'')
  norm_num at h₁ h₂ h₃
  rw [hx, show x = 1 / 4 by linarith, show y = 1 / 2 by linarith, show z = 3 / 4 by linarith]

/-- (1) 後半：平面 LMN がつねに通る点はただ一つ。 -/
theorem isFixedPoint_unique {O A B C : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    {P Q : Space} (hP : IsFixedPoint O A B C P) (hQ : IsFixedPoint O A B C Q) : P = Q :=
  vsub_left_cancel ((vsub_eq_of_isFixedPoint h hP).trans (vsub_eq_of_isFixedPoint h hQ).symm)

/-- (1) 平面 LMN は s, t, u の値に無関係な一定の点 P を通り，そのような P はただ一つ。 -/
theorem part1 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space)) :
    ∃! P, IsFixedPoint O A B C P := by
  obtain ⟨P, hP⟩ := Common.PlaneFixedPoint.part1 O A B C h
  exact ⟨P, hP, fun Q hQ ↦ isFixedPoint_unique h hQ hP⟩

/-- OP = (1/4)OA + (1/2)OB + (3/4)OC のとき，OA, OB, OC をそれぞれ PA, PB, PC に移す
線形写像があり，その行列式の絶対値は 1/2。 -/
theorem exists_linearMap_det {O A B C P : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    (hP : P -ᵥ O = (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) + (3 / 4 : ℝ) • (C -ᵥ O)) :
    ∃ g : Space →ₗ[ℝ] Space, |LinearMap.det g| = 1 / 2 ∧ g (A -ᵥ O) = A -ᵥ P ∧
      g (B -ᵥ O) = B -ᵥ P ∧ g (C -ᵥ O) = C -ᵥ P := by
  have hli : LinearIndependent ℝ ![A -ᵥ O, B -ᵥ O, C -ᵥ O] := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    rw [Fin.sum_univ_three] at hw
    obtain ⟨h₀, h₁, h₂⟩ := eq_zero_of_not_coplanar h hw
    intro i
    fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb₀ : b 0 = A -ᵥ O := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb₁ : b 1 = B -ᵥ O := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb₂ : b 2 = C -ᵥ O := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  let e := b.equivFun.symm
  let Mat : Matrix (Fin 3) (Fin 3) ℝ := !![3 / 4, -1 / 4, -1 / 4; -1 / 2, 1 / 2, -1 / 2;
    -3 / 4, -3 / 4, 1 / 4]
  let g := (e : (Fin 3 → ℝ) →ₗ[ℝ] Space) ∘ₗ Matrix.toLin' Mat ∘ₗ (e.symm : Space →ₗ[ℝ] _)
  have hg : ∀ i, g (b i) = ∑ j, Mat j i • b j := fun i ↦ by
    simp [g, e, Finsupp.single_eq_pi_single, Module.Basis.equivFun_symm_apply]
  have hPA : ∀ X : Space, X -ᵥ P = (X -ᵥ O) - (P -ᵥ O) := fun X ↦
    (vsub_sub_vsub_cancel_right X P O).symm
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_three]
    norm_num [Mat]
  · have := hg 0
    simp only [Fin.sum_univ_three, hb₀, hb₁, hb₂] at this
    rw [this, hPA, hP]
    norm_num [Mat]
    module
  · have := hg 1
    simp only [Fin.sum_univ_three, hb₀, hb₁, hb₂] at this
    rw [this, hPA, hP]
    norm_num [Mat]
    module
  · have := hg 2
    simp only [Fin.sum_univ_three, hb₀, hb₁, hb₂] at this
    rw [this, hPA, hP]
    norm_num [Mat]
    module

/-- OP = (1/4)OA + (1/2)OB + (3/4)OC のとき，四面体 PABC は四面体 OABC の行列式の絶対値が
1/2 のアフィン写像による像なので，体積は 1/2 倍。 -/
theorem volume_convexHull_eq {O A B C P : Space} (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    (hP : P -ᵥ O = (1 / 4 : ℝ) • (A -ᵥ O) + (1 / 2 : ℝ) • (B -ᵥ O) + (3 / 4 : ℝ) • (C -ᵥ O)) :
    volume (convexHull ℝ ({P, A, B, C} : Set Space)) =
      ENNReal.ofReal (1 / 2) * volume (convexHull ℝ ({O, A, B, C} : Set Space)) := by
  obtain ⟨g, hdet, hA, hB, hC⟩ := exists_linearMap_det h hP
  set c := P - g O
  have hf : ∀ S : Set Space, (fun x ↦ x + c) '' (g '' S) =
      (g.toAffineMap + AffineMap.const ℝ Space c) '' S := fun S ↦ by
    rw [Set.image_image]
    rfl
  have hset : convexHull ℝ ({P, A, B, C} : Set Space) =
      (fun x ↦ x + c) '' (g '' convexHull ℝ {O, A, B, C}) := by
    have e : ∀ x, (g.toAffineMap + AffineMap.const ℝ Space c) x = g x + c := fun _ ↦ rfl
    simp only [vsub_eq_sub, map_sub] at hA hB hC
    have eO : g O + c = P := by simp only [c]; abel
    have eA : g A + c = A := by simp only [c]; linear_combination (norm := module) hA
    have eB : g B + c = B := by simp only [c]; linear_combination (norm := module) hB
    have eC : g C + c = C := by simp only [c]; linear_combination (norm := module) hC
    rw [hf, AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, e, eO, eA, eB, eC]
  rw [hset, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap, hdet]

/-- (2) 四面体 OABC の体積を V とすると，四面体 PABC の体積は V/2。 -/
theorem part2 (O A B C : Space) (h : ¬ Coplanar ℝ ({O, A, B, C} : Set Space))
    (P : Space) (hP : IsFixedPoint O A B C P) :
    tetraVolume P A B C = tetraVolume O A B C / 2 := by
  rw [tetraVolume, tetraVolume, volume_convexHull_eq h (vsub_eq_of_isFixedPoint h hP),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  ring

end NyushiMath.Kyoto.Y2025.Science.Problem04
