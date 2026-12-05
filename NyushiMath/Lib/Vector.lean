module

public import Mathlib

/-!
# 空間ベクトル

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 共面条件：OX = a OL + b OM + c ON，a + b + c = 1 ならば X は平面 LMN 上にある。
  逆に，4点 A, D, E, P が同一平面上にあり AD, AE が1次独立ならば AP = s AD + u AE と書ける。
- 4点 O, A, B, C が同一平面上にないとき，OA, OB, OC は1次独立で，
  OX を OA, OB, OC で表す係数はただ一通り（係数比較）。
-/

@[expose] public section

namespace NyushiMath

/-- 共面条件：OX = a OL + b OM + c ON，a + b + c = 1 ならば，点 X は平面 LMN 上にある。 -/
theorem mem_affineSpan_of_vsub_eq {O L M N X : EuclideanSpace ℝ (Fin 3)} {a b c : ℝ}
    (habc : a + b + c = 1) (hX : X -ᵥ O = a • (L -ᵥ O) + b • (M -ᵥ O) + c • (N -ᵥ O)) :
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

/-- 共面条件（逆）：4点 A, D, E, P が同一平面上にあり，AD→, AE→ が1次独立ならば，
AP→ = s AD→ + u AE→ をみたす実数 s, u がある。 -/
theorem exists_eq_add_of_coplanar {A D E P : EuclideanSpace ℝ (Fin 3)}
    (hc : Coplanar ℝ ({A, D, E, P} : Set (EuclideanSpace ℝ (Fin 3))))
    (hi : LinearIndependent ℝ ![D -ᵥ A, E -ᵥ A]) :
    ∃ s u : ℝ, P -ᵥ A = s • (D -ᵥ A) + u • (E -ᵥ A) := by
  have hle : Submodule.span ℝ {D -ᵥ A, E -ᵥ A} ≤
      vectorSpan ℝ ({A, D, E, P} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
    · exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  have hfin := hc.finiteDimensional_vectorSpan
  have h2 : Module.finrank ℝ (Submodule.span ℝ {D -ᵥ A, E -ᵥ A}) = 2 := by
    have := finrank_span_eq_card hi
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      ← Set.insert_eq] at this
    simpa using this
  have heq := Submodule.eq_of_le_of_finrank_le hle
    (by rw [h2]; exact coplanar_iff_finrank_le_two.1 hc)
  have hP : P -ᵥ A ∈ Submodule.span ℝ {D -ᵥ A, E -ᵥ A} :=
    heq ▸ vsub_mem_vectorSpan ℝ (by simp) (by simp)
  obtain ⟨s, u, h⟩ := Submodule.mem_span_pair.1 hP
  exact ⟨s, u, h.symm⟩

/-- 4点 O, A, B, C が同一平面上にないとき，OA→, OB→, OC→ は1次独立：
x OA→ + y OB→ + z OC→ = 0 ならば x = y = z = 0。 -/
theorem eq_zero_of_not_coplanar {O A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set (EuclideanSpace ℝ (Fin 3))))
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

/-- 係数比較：4点 O, A, B, C が同一平面上にないとき，OX→ を OA→, OB→, OC→ で表す係数は
ただ一通り。 -/
theorem coeff_eq_of_not_coplanar {O A B C : EuclideanSpace ℝ (Fin 3)}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set (EuclideanSpace ℝ (Fin 3))))
    {x y z x' y' z' : ℝ}
    (he : x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) =
      x' • (A -ᵥ O) + y' • (B -ᵥ O) + z' • (C -ᵥ O)) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_not_coplanar h (x := x - x') (y := y - y') (z := z - z')
    (by linear_combination (norm := module) he)
  exact ⟨by linarith, by linarith, by linarith⟩

end NyushiMath
