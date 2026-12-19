module

public import Mathlib

/-!
# 空間ベクトル

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 3点を通る平面上の点のベクトル表示：X が3点 O, P, Q を通る平面上にある ⇔
  OX = s OP + t OQ と書ける。任意の点 O から見ると，X が平面 LMN 上にある ⇔
  OX = a OL + b OM + c ON，a + b + c = 1 と書ける。
- 共面条件（逆）：4点 A, D, E, P が同一平面上にあり AD, AE が1次独立ならば AP = s AD + u AE と
  書ける。
- 4点 O, A, B, C が同一平面上にないとき，OA, OB, OC は1次独立で，
  OX を OA, OB, OC で表す係数はただ一通り（係数比較）。

点は実ベクトル空間 `V` の元とする（座標空間 `EuclideanSpace ℝ (Fin 3)`・`ℝ × ℝ × ℝ` のどちらにも
使う）。

平面上の点のベクトル表示について，Mathlib には平面を `affineSpan` で表した形はなく，
`AffineSubspace.vsub_right_mem_direction_iff_mem`・`direction_affineSpan`・
`vectorSpan_eq_span_vsub_set_right`・`Submodule.mem_span_pair` を組み合わせて示す。
-/

@[expose] public section

namespace NyushiMath

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- 3点を通る平面上の点のベクトル表示：点 X が3点 O, P, Q を通る平面上にあるのは，
OX→ = s OP→ + t OQ→ をみたす実数 s, t があるとき。 -/
theorem mem_affineSpan_iff_exists_vsub_eq {O P Q X : V} :
    X ∈ affineSpan ℝ {O, P, Q} ↔ ∃ s t : ℝ, X -ᵥ O = s • (P -ᵥ O) + t • (Q -ᵥ O) := by
  have hO : O ∈ ({O, P, Q} : Set V) := by simp
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ hO),
    direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hO, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton, vsub_self, Submodule.span_insert_zero,
    Submodule.mem_span_pair]
  exact exists₂_congr fun s t ↦ eq_comm

/-- 共面条件：OX→ = a OL→ + b OM→ + c ON→，a + b + c = 1 ならば，点 X は平面 LMN 上にある。 -/
theorem mem_affineSpan_of_vsub_eq {O L M N X : V} {a b c : ℝ}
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

/-- 平面上の点のベクトル表示（任意の点 O から見た形）：点 X が3点 L, M, N を通る平面上にあるのは，
OX→ = a OL→ + b OM→ + c ON→（a + b + c = 1）をみたす実数 a, b, c があるとき。
`mem_affineSpan_iff_exists_vsub_eq`（O = L の場合）で a = 1 - b - c とおいたもの。 -/
theorem mem_affineSpan_iff_exists_add_eq_one {O L M N X : V} :
    X ∈ affineSpan ℝ {L, M, N} ↔ ∃ a b c : ℝ, a + b + c = 1 ∧
      X -ᵥ O = a • (L -ᵥ O) + b • (M -ᵥ O) + c • (N -ᵥ O) := by
  constructor
  · intro hX
    obtain ⟨s, t, h⟩ := mem_affineSpan_iff_exists_vsub_eq.1 hX
    refine ⟨1 - s - t, s, t, by ring, ?_⟩
    simp only [vsub_eq_sub] at h ⊢
    linear_combination (norm := module) h
  · rintro ⟨a, b, c, habc, hX⟩
    exact mem_affineSpan_of_vsub_eq habc hX

/-- 共面条件（逆）：4点 A, D, E, P が同一平面上にあり，AD→, AE→ が1次独立ならば，
AP→ = s AD→ + u AE→ をみたす実数 s, u がある。 -/
theorem exists_eq_add_of_coplanar {A D E P : V}
    (hc : Coplanar ℝ ({A, D, E, P} : Set V))
    (hi : LinearIndependent ℝ ![D -ᵥ A, E -ᵥ A]) :
    ∃ s u : ℝ, P -ᵥ A = s • (D -ᵥ A) + u • (E -ᵥ A) := by
  have hle : Submodule.span ℝ {D -ᵥ A, E -ᵥ A} ≤
      vectorSpan ℝ ({A, D, E, P} : Set V) := by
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
theorem eq_zero_of_not_coplanar {O A B C : V}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set V))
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
theorem coeff_eq_of_not_coplanar {O A B C : V}
    (h : ¬ Coplanar ℝ ({O, A, B, C} : Set V))
    {x y z x' y' z' : ℝ}
    (he : x • (A -ᵥ O) + y • (B -ᵥ O) + z • (C -ᵥ O) =
      x' • (A -ᵥ O) + y' • (B -ᵥ O) + z' • (C -ᵥ O)) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_not_coplanar h (x := x - x') (y := y - y') (z := z - z')
    (by linear_combination (norm := module) he)
  exact ⟨by linarith, by linarith, by linarith⟩

end NyushiMath
