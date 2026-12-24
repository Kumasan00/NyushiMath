module

public import Mathlib

/-!
# 底辺・底面や角を共有する三角形・四面体の面積比・体積比

受験数学で証明なしに使われるが Mathlib に（その形では）ないもの。

- 底面 ABC を共有する四面体 PABC と OABC の体積比は高さの比で，高さの比は直線 OP と平面 ABC の
  交点 Q で分けた線分比 QP : QO。すなわち平面 ABC 上の点 Q について QP→ = k QO→ ならば，
  四面体 PABC の体積は四面体 OABC の体積の |k| 倍。三角形（底辺 BC を共有する △PBC と △OBC）も同じ。
- 角 X を共有する三角形の面積比は，角をはさむ2辺の長さの比の積：辺 XY 上の点 M と辺 XZ 上の点 N に
  ついて △XMN = △XYZ・(XM/XY)・(XN/XZ)。

一般形は有限次元の実ベクトル空間の加法的 Haar 測度で，単体について示す。底面を共有する場合は，
平面 A₁ ⋯ Aₙ の点を動かさず O を P に移すアフィン写像の線形部分の行列式が k であることによる。
角（頂点 X と，X から出る n 本の辺の直線）を共有する場合は，X を原点とみて各辺の方向に s₁, …, sₙ 倍する
線形写像の行列式が s₁ ⋯ sₙ であることによる。
図形は頂点の凸包 `convexHull`，面積・体積は `volume` で表す。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Pointwise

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
        simp [Matrix.one_apply, Finsupp.single_apply, Matrix.mul_apply]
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

/-- 角を共有する単体の体積比は辺の比の積（一般形）：n 次元の実ベクトル空間で，頂点 X を共有する2つの
単体 XM₁ ⋯ Mₙ，XA₁ ⋯ Aₙ が XMᵢ→ = sᵢ XAᵢ→（i = 1, …, n）を満たすならば，体積は |s₁ ⋯ sₙ| 倍。
n = 2 なら三角形，n = 3 なら四面体で，Mᵢ が辺の延長上にある場合も含む。 -/
theorem addHaar_convexHull_insert_of_forall_sub_eq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {n : ℕ} (hn : Module.finrank ℝ E = n) (X : E) {A M : Fin n → E}
    {s : Fin n → ℝ} (h : ∀ i, M i - X = s i • (A i - X)) :
    μ (convexHull ℝ (insert X (range M))) =
      ENNReal.ofReal |∏ i, s i| * μ (convexHull ℝ (insert X (range A))) := by
  -- E を ℝⁿ と同一視し，L は基本ベクトル eᵢ を Aᵢ - X に移す線形写像，D は eᵢ を sᵢeᵢ に移す線形写像
  let b : Module.Basis (Fin n) ℝ E := Module.finBasisOfFinrankEq ℝ E hn
  set L : E →ₗ[ℝ] E := b.constr ℝ fun i ↦ A i - X
  set D : E →ₗ[ℝ] E := Matrix.toLin b b (Matrix.diagonal s)
  have hL (i : Fin n) : L (b i) = A i - X := b.constr_basis ℝ _ i
  have hD (i : Fin n) : D (b i) = s i • b i := by
    simp [D, Matrix.toLin_self, Matrix.diagonal_apply, ite_smul]
  have hdet : LinearMap.det D = ∏ i, s i := by
    rw [LinearMap.det_toLin, Matrix.det_diagonal]
  -- 頂点が X，X + F(eᵢ) の単体は，基準の単体 T（頂点が 0，eᵢ）の像 F(T) を X だけ平行移動したもの
  have key (F : E →ₗ[ℝ] E) {P : Fin n → E} (hF : ∀ i, F (b i) = P i - X) :
      μ (convexHull ℝ (insert X (range P))) =
        ENNReal.ofReal |LinearMap.det F| * μ (convexHull ℝ (insert 0 (range b))) := by
    have hset : insert X (range P) = X +ᵥ F '' insert 0 (range b) := by
      rw [image_insert_eq, map_zero, ← range_comp, ← image_vadd, image_insert_eq, ← range_comp]
      congr
      · simp
      · funext i
        simp [hF]
    rw [hset, convexHull_vadd, measure_vadd, ← F.image_convexHull,
      Measure.addHaar_image_linearMap]
  rw [key L hL, key (L ∘ₗ D) fun i ↦ by rw [LinearMap.comp_apply, hD, map_smul, hL, h],
    LinearMap.det_comp, hdet, mul_comm (LinearMap.det L), abs_mul,
    ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]

/-- 角を共有する三角形の面積比：座標平面で，辺 XY 上の点 M と辺 XZ 上の点 N について
△XMN = △XYZ・(XM/XY)・(XN/XZ)。`addHaar_convexHull_insert_of_forall_sub_eq_smul` で
`EuclideanSpace ℝ (Fin 2)` の n = 2，0 ≤ sᵢ ≤ 1 の場合。 -/
theorem area_triangle_corner {X Y Z M N : EuclideanSpace ℝ (Fin 2)} (hY : X ≠ Y) (hZ : X ≠ Z)
    (hM : M ∈ segment ℝ X Y) (hN : N ∈ segment ℝ X Z) :
    (volume (convexHull ℝ {X, M, N})).toReal =
      (volume (convexHull ℝ {X, Y, Z})).toReal * (dist X M / dist X Y) *
        (dist X N / dist X Z) := by
  rw [segment_eq_image_lineMap] at hM hN
  obtain ⟨s, hs, rfl⟩ := hM
  obtain ⟨t, ht, rfl⟩ := hN
  have h := addHaar_convexHull_insert_of_forall_sub_eq_smul volume (n := 2) (by simp) X
    (A := ![Y, Z]) (M := ![AffineMap.lineMap X Y s, AffineMap.lineMap X Z t]) (s := ![s, t])
    (Fin.forall_fin_two.2 ⟨by simp [AffineMap.lineMap_apply], by simp [AffineMap.lineMap_apply]⟩)
  simp only [Matrix.range_cons_cons_empty, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_nonneg (mul_nonneg hs.1 ht.1), dist_left_lineMap, dist_left_lineMap,
    mul_div_cancel_right₀ _ (dist_ne_zero.2 hY), mul_div_cancel_right₀ _ (dist_ne_zero.2 hZ),
    Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1]
  ring

end NyushiMath
