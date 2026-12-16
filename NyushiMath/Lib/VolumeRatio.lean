module

public import Mathlib

/-!
# 底辺・底面を共有する三角形・四面体の面積比・体積比

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 底面 ABC を共有する四面体 PABC と OABC の体積比は高さの比で，高さの比は直線 OP と平面 ABC の
  交点 Q で分けた線分比 QP : QO。すなわち平面 ABC 上の点 Q について QP→ = k QO→ ならば，
  四面体 PABC の体積は四面体 OABC の体積の |k| 倍。三角形（底辺 BC を共有する △PBC と △OBC）も同じ。

一般形は有限次元の実ベクトル空間の加法的 Haar 測度で，頂点 A₁, …, Aₙ を共有する2つの単体について
示す。平面 A₁ ⋯ Aₙ の点を動かさず O を P に移すアフィン写像の線形部分の行列式が k であることによる。
図形は頂点の凸包 `convexHull`，面積・体積は `volume` で表す。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set

/-- 底面を共有する単体の体積比は高さの比（一般形）：n 次元の実ベクトル空間で，頂点 A₁, …, Aₙ を
共有する2つの単体 PA₁ ⋯ Aₙ，OA₁ ⋯ Aₙ について，A₁, …, Aₙ を通る平面上の点 Q が QP→ = k QO→ を
満たすならば，体積は |k| 倍。 -/
theorem addHaar_convexHull_insert_of_sub_eq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {n : ℕ} (hn : Module.finrank ℝ E = n) (A : Fin n → E) {O P Q : E}
    (hQ : Q ∈ affineSpan ℝ (range A)) {k : ℝ} (hk : P - Q = k • (O - Q)) :
    μ (convexHull ℝ (insert P (range A))) =
      ENNReal.ofReal |k| * μ (convexHull ℝ (insert O (range A))) := by
  -- Q があるので n ≥ 1。
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · rw [range_eq_empty A, AffineSubspace.span_empty] at hQ
      exact absurd hQ (AffineSubspace.notMem_bot _ _ _)
    · exact ⟨m, rfl⟩
  set H := affineSpan ℝ (range A)
  by_cases hO : O ∈ H
  -- O が平面上にあれば P も平面上にあり，どちらの単体も平面に含まれて体積 0。
  · have hne : H ≠ ⊤ := by
      intro htop
      have h₁ := finrank_vectorSpan_range_le ℝ A (n := m) (by simp)
      rw [← direction_affineSpan, show affineSpan ℝ (range A) = ⊤ from htop,
        AffineSubspace.direction_top, finrank_top, hn] at h₁
      omega
    have hP : P ∈ H := by
      have := AffineMap.lineMap_mem k hQ hO
      rwa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hk, sub_add_cancel] at this
    have hsub {X : E} (hX : X ∈ H) : convexHull ℝ (insert X (range A)) ⊆ H :=
      (convexHull_subset_affineSpan _).trans
        (affineSpan_le.2 (insert_subset hX (subset_affineSpan ℝ _)))
    rw [measure_mono_null (hsub hP) (Measure.addHaar_affineSubspace μ H hne),
      measure_mono_null (hsub hO) (Measure.addHaar_affineSubspace μ H hne), mul_zero]
  · set w := O - Q
    have hw : w ∉ H.direction := fun h ↦ hO (by
      simpa [w] using AffineSubspace.vadd_mem_of_mem_direction h hQ)
    -- 平面の方向で 0，w で 1 になる1次式 φ。
    obtain ⟨f, hfw, hVf⟩ := Submodule.exists_le_ker_of_notMem hw
    set φ := (f w)⁻¹ • f
    have hφw : φ w = 1 := by simp [φ, hfw]
    have hφV (v : E) (hv : v ∈ H.direction) : φ v = 0 := by
      simp [φ, LinearMap.mem_ker.1 (hVf hv)]
    -- g(v) = v + (k - 1)φ(v)w は平面の方向を動かさず，w を kw に移す。
    set g : E →ₗ[ℝ] E := LinearMap.id + (k - 1) • φ.smulRight w
    have hg (v : E) : g v = v + ((k - 1) * φ v) • w := by
      simp [g, mul_smul]
    -- det g = 1 + (k - 1)φ(w) = k（行列式の補題 det(1 + uvᵀ) = 1 + v · u）。
    have hdet : LinearMap.det g = k := by
      set b := Module.finBasis ℝ E
      have hmat : LinearMap.toMatrix b b g = 1 +
          Matrix.replicateCol (Fin 1) (fun i ↦ (k - 1) * b.repr w i) *
            Matrix.replicateRow (Fin 1) (fun j ↦ φ (b j)) := by
        ext i j
        rw [LinearMap.toMatrix_apply, hg, map_add, map_smul, b.repr_self]
        simp [Matrix.one_apply, Finsupp.single_apply, Matrix.mul_apply, eq_comm]
        ring
      have hsum : ∑ j, φ (b j) * ((k - 1) * b.repr w j) = (k - 1) * φ w := by
        conv_rhs => rw [← b.sum_repr w]
        rw [map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; ring
      rw [← LinearMap.det_toMatrix b, hmat]
      refine (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) _ _).trans ?_
      rw [dotProduct, hsum, hφw]
      ring
    -- アフィン写像 F(x) = g(x - Q) + Q は A₁, …, Aₙ を動かさず，O を P に移す。
    set c := Q - g Q
    have hF (S : Set E) : (fun x ↦ x + c) '' (g '' S) =
        (g.toAffineMap + AffineMap.const ℝ E c) '' S := by
      rw [Set.image_image]
      rfl
    have hFx (x : E) : (g.toAffineMap + AffineMap.const ℝ E c) x = g x + c := rfl
    have hFA (i : Fin (m + 1)) : g (A i) + c = A i := by
      have hv : A i - Q ∈ H.direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (mem_range_self i)) hQ
      have := hg (A i - Q)
      rw [hφV _ hv, mul_zero, zero_smul, add_zero, map_sub] at this
      simp only [c]
      linear_combination (norm := module) this
    have hFO : g O + c = P := by
      have := hg w
      rw [hφw, map_sub] at this
      simp only [c]
      linear_combination (norm := module) this - hk
    have hset : convexHull ℝ (insert P (range A)) =
        (fun x ↦ x + c) '' (g '' convexHull ℝ (insert O (range A))) := by
      rw [hF, AffineMap.image_convexHull, image_insert_eq, hFx, hFO, ← range_comp]
      congr
      funext i
      exact ((hFx _).trans (hFA i)).symm
    rw [hset, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap,
      hdet]

/-- 底面を共有する四面体の体積比は高さの比：座標空間で，平面 ABC 上の点 Q が QP→ = k QO→ を
満たすならば，四面体 PABC の体積は四面体 OABC の体積の |k| 倍。
`addHaar_convexHull_insert_of_sub_eq_smul` で `ℝ × ℝ × ℝ` の n = 3 の場合。 -/
theorem volume_tetrahedron_of_sub_eq_smul {A B C O P Q : ℝ × ℝ × ℝ}
    (hQ : Q ∈ affineSpan ℝ {A, B, C}) {k : ℝ} (hk : P - Q = k • (O - Q)) :
    (volume (convexHull ℝ {P, A, B, C})).toReal =
      |k| * (volume (convexHull ℝ {O, A, B, C})).toReal := by
  -- ℝ × ℝ × ℝ の体積は Haar 測度（インスタンス探索が届かないので明示する）
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hr : range ![A, B, C] = {A, B, C} := by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]
  have h := addHaar_convexHull_insert_of_sub_eq_smul volume (n := 3) (by simp) ![A, B, C]
    (hr ▸ hQ) hk
  rw [hr] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg k)]

/-- 底面を共有する四面体の体積比は高さの比：座標空間で，平面 ABC 上の点 Q が QP→ = k QO→ を
満たすならば，四面体 PABC の体積は四面体 OABC の体積の |k| 倍。
`addHaar_convexHull_insert_of_sub_eq_smul` で `EuclideanSpace ℝ (Fin 3)` の n = 3 の場合。 -/
theorem volume_tetrahedron_of_sub_eq_smul_fin_three {A B C O P Q : EuclideanSpace ℝ (Fin 3)}
    (hQ : Q ∈ affineSpan ℝ {A, B, C}) {k : ℝ} (hk : P - Q = k • (O - Q)) :
    (volume (convexHull ℝ {P, A, B, C})).toReal =
      |k| * (volume (convexHull ℝ {O, A, B, C})).toReal := by
  have hr : range ![A, B, C] = {A, B, C} := by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]
  have h := addHaar_convexHull_insert_of_sub_eq_smul volume (n := 3) (by simp) ![A, B, C]
    (hr ▸ hQ) hk
  rw [hr] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg k)]

/-- 底辺を共有する三角形の面積比は高さの比：座標平面で，直線 BC 上の点 Q が QP→ = k QO→ を
満たすならば，△PBC の面積は △OBC の面積の |k| 倍。
`addHaar_convexHull_insert_of_sub_eq_smul` で `ℝ × ℝ` の n = 2 の場合。 -/
theorem volume_triangle_of_sub_eq_smul {B C O P Q : ℝ × ℝ} (hQ : Q ∈ line[ℝ, B, C]) {k : ℝ}
    (hk : P - Q = k • (O - Q)) :
    (volume (convexHull ℝ {P, B, C})).toReal = |k| * (volume (convexHull ℝ {O, B, C})).toReal := by
  have hr : range ![B, C] = {B, C} := Matrix.range_cons_cons_empty B C _
  have h := addHaar_convexHull_insert_of_sub_eq_smul volume (n := 2) (by simp) ![B, C]
    (hr ▸ hQ) hk
  rw [hr] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg k)]

/-- 底辺を共有する三角形の面積比は高さの比：座標平面で，直線 BC 上の点 Q が QP→ = k QO→ を
満たすならば，△PBC の面積は △OBC の面積の |k| 倍。
`addHaar_convexHull_insert_of_sub_eq_smul` で `EuclideanSpace ℝ (Fin 2)` の n = 2 の場合。 -/
theorem volume_triangle_of_sub_eq_smul_fin_two {B C O P Q : EuclideanSpace ℝ (Fin 2)}
    (hQ : Q ∈ line[ℝ, B, C]) {k : ℝ} (hk : P - Q = k • (O - Q)) :
    (volume (convexHull ℝ {P, B, C})).toReal = |k| * (volume (convexHull ℝ {O, B, C})).toReal := by
  have hr : range ![B, C] = {B, C} := Matrix.range_cons_cons_empty B C _
  have h := addHaar_convexHull_insert_of_sub_eq_smul volume (n := 2) (by simp) ![B, C]
    (hr ▸ hQ) hk
  rw [hr] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg k)]

end NyushiMath
