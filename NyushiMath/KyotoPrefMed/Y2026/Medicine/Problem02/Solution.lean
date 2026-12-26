module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.RegularPolygon
import NyushiMath.Lib.Triangle

/-!
# 京都府立医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2026/Medicine/Problem02/README.md)

正 n 角形の頂点を `V : Fin n → Plane` で表す。線分は平面の点集合で，異なる 2 つの線分の選び方は
A の 2 元部分集合で表し，どの選び方も同様に確からしいとする。
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem02

open EuclideanGeometry Filter Topology

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- V₀V₁…V_{n-1} が正 n 角形：へこみのない n 角形（各辺を通る直線に関して，残りの頂点がすべて
同じ側にある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod n で考え，
Vᵢ の両隣の頂点は Vᵢ₋₁，Vᵢ₊₁。 -/
def IsRegularPolygon {n : ℕ} [NeZero n] (V : Fin n → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k)) ∧
    (∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1))) ∧
    ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1))

/-- n ≧ 3 のとき，正 n 角形が存在する：円に内接する正 n 角形の存在で，中心 0，半径 1 とする。 -/
theorem exists_isRegularPolygon {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∃ V : Fin n → Plane, IsRegularPolygon V := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨V, -, -, hconv, hside, hangle⟩ := NyushiMath.exists_regularPolygon (E := Plane) n hn
    0 (EuclideanSpace.single 0 1) one_pos (by simp)
  exact ⟨V, hconv, fun i j ↦ by rw [hside, hside], hangle⟩

/-- 正 n 角形 K：頂点の凸包（内部と周からなる）。 -/
def K {n : ℕ} (V : Fin n → Plane) : Set Plane := convexHull ℝ (Set.range V)

open scoped Classical in
/-- A：正 n 角形の辺と対角線からなる線分全体の集合。辺は隣り合う 2 頂点を，対角線は隣り合わない
2 頂点を結ぶ線分なので，合わせて，異なる 2 頂点を結ぶ線分全体になる。 -/
noncomputable def A {n : ℕ} (V : Fin n → Plane) : Finset (Set Plane) :=
  Finset.univ.offDiag.image fun e : Fin n × Fin n ↦ segment ℝ (V e.1) (V e.2)

/-- A から異なる 2 つの線分を選ぶ選び方：A の 2 元部分集合（どれも同様に確からしい）。 -/
noncomputable def choices {n : ℕ} (V : Fin n → Plane) : Finset (Finset (Set Plane)) :=
  (A V).powersetCard 2

/-- 断片の個数 k：選んだ線分の集合 s について，K（周を含む）から s の線分上の点をすべて除いた残りの
連結成分（線分を横切らずに行ける範囲）の個数。2 つの線分がともに辺のときは，K の周の一部が
除かれるだけで残りはつながっているので，問題文のただし書きの k = 1 はこの定義に含まれる。 -/
noncomputable def pieces {n : ℕ} (V : Fin n → Plane) (s : Finset (Set Plane)) : ℕ :=
  Nat.card (ConnectedComponents ↥(K V \ ⋃ ℓ ∈ s, ℓ))

/-- 断片の個数が k となる確率 p_k：同様に確からしい選び方のうち，断片の個数が k であるものの割合。 -/
noncomputable def p {n : ℕ} (V : Fin n → Plane) (k : ℕ) : ℝ :=
  ((choices V).filter fun s ↦ pieces V s = k).card / (choices V).card

/-- 断片の個数の期待値 E_n：同様に確からしい選び方すべてにわたる断片の個数の平均。 -/
noncomputable def expectation {n : ℕ} (V : Fin n → Plane) : ℝ :=
  (∑ s ∈ choices V, (pieces V s : ℝ)) / (choices V).card

/-! ### 残りの部分の連結成分 -/

/-- 値が有限個の連続な（局所的に一定な）関数 f の各値をとる部分がつながっているなら，連結成分の個数は f の
とる値の個数に等しい。 -/
theorem card_connectedComponents_eq {X ι : Type*} [TopologicalSpace X] [TopologicalSpace ι]
    [DiscreteTopology ι] {f : X → ι} (hf : Continuous f)
    (hpre : ∀ i, IsPreconnected (f ⁻¹' {i})) :
    Nat.card (ConnectedComponents X) = (Set.range f).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective
    (fun q ↦ ⟨hf.connectedComponentsLift q, ?_⟩) ⟨?_, ?_⟩)
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    exact ⟨x, by simp⟩
  · intro q q' h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q'
    have h' : f x = f y := by simpa using h
    rw [ConnectedComponents.coe_eq_coe']
    exact (hpre (f y)).subset_connectedComponent rfl h'
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, by simp⟩

/-- 直線の式 M₁，M₂（1 次関数）で，凸集合 K と直線 M₁ = 0，M₂ = 0 の共通部分が線分 S₁，S₂ であるとき，
K から S₁，S₂ を除いた残りの連結成分の個数は，残りの点での M₁，M₂ の符号の組の種類の数に等しい。 -/
theorem card_connectedComponents_diff {K S₁ S₂ : Set Plane} (hK : Convex ℝ K)
    {M₁ M₂ : Plane →ᵃ[ℝ] ℝ} (h₁ : ∀ x ∈ K, M₁ x = 0 ↔ x ∈ S₁) (h₂ : ∀ x ∈ K, M₂ x = 0 ↔ x ∈ S₂) :
    Nat.card (ConnectedComponents ↥(K \ (S₁ ∪ S₂))) =
      {s : Prop × Prop | ∃ x ∈ K, M₁ x ≠ 0 ∧ M₂ x ≠ 0 ∧ s = (0 < M₁ x, 0 < M₂ x)}.ncard := by
  classical
  have hc₁ : Continuous M₁ := M₁.continuous_of_finiteDimensional
  have hc₂ : Continuous M₂ := M₂.continuous_of_finiteDimensional
  have hne : ∀ x : ↥(K \ (S₁ ∪ S₂)), M₁ x ≠ 0 ∧ M₂ x ≠ 0 := fun x ↦
    ⟨fun h ↦ x.property.2 (.inl ((h₁ x x.property.1).1 h)),
      fun h ↦ x.property.2 (.inr ((h₂ x x.property.1).1 h))⟩
  let _ : TopologicalSpace (Prop × Prop) := ⊥
  have : DiscreteTopology (Prop × Prop) := ⟨rfl⟩
  set f : ↥(K \ (S₁ ∪ S₂)) → Prop × Prop := fun x ↦ (0 < M₁ x, 0 < M₂ x) with hfdef
  -- 符号は局所的に一定
  have hloc : ∀ {M : Plane →ᵃ[ℝ] ℝ}, Continuous M → ∀ x : ↥(K \ (S₁ ∪ S₂)), M x ≠ 0 →
      ∀ᶠ y : ↥(K \ (S₁ ∪ S₂)) in 𝓝 x, (0 < M y) = (0 < M x) := by
    intro M hM x hx
    have hM' : Continuous fun y : ↥(K \ (S₁ ∪ S₂)) ↦ M y := hM.comp continuous_subtypeVal
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [hM'.continuousAt.eventually_lt_const h] with y hy
      exact propext ⟨fun h' ↦ absurd h' hy.not_gt, fun h' ↦ absurd h' h.not_gt⟩
    · filter_upwards [hM'.continuousAt.eventually_const_lt h] with y hy
      simp [hy, h]
  have hf : Continuous f := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq f).2 fun x ↦ ?_)
    filter_upwards [hloc hc₁ x (hne x).1, hloc hc₂ x (hne x).2] with y h h'
    simp only [hfdef, h, h']
  rw [card_connectedComponents_eq hf]
  · congr 1
    ext s
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property.1, (hne x).1, (hne x).2, rfl⟩
    · rintro ⟨x, hx, hx₁, hx₂, rfl⟩
      exact ⟨⟨x, hx, by
        rintro (h | h)
        exacts [hx₁ ((h₁ x hx).2 h), hx₂ ((h₂ x hx).2 h)]⟩, rfl⟩
  · -- 符号の組ごとの部分は凸
    have hside : ∀ (M : Plane →ᵃ[ℝ] ℝ) (P : Prop), Convex ℝ {x | M x ≠ 0 ∧ ((0 < M x) = P)} := by
      intro M P
      by_cases hP : P
      · convert (convex_Ioi (0 : ℝ)).affine_preimage M using 1
        ext x
        simp only [hP, eq_iff_iff, iff_true, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
      · convert (convex_Iio (0 : ℝ)).affine_preimage M using 1
        ext x
        simp only [hP, eq_iff_iff, iff_false, not_lt, Set.mem_ofPred_eq, Set.mem_preimage,
          Set.mem_Iio]
        exact ⟨fun h ↦ lt_of_le_of_ne h.2 h.1, fun h ↦ ⟨h.ne, h.le⟩⟩
    rintro ⟨P, Q⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert ((hK.inter (hside M₁ P)).inter (hside M₂ Q)).isPreconnected using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := Prod.ext_iff.1 hy
      exact ⟨⟨y.property.1, (hne y).1, hy'.1⟩, (hne y).2, hy'.2⟩
    · rintro ⟨⟨hx, hx₁, hP⟩, hx₂, hQ⟩
      refine ⟨⟨x, hx, ?_⟩, Prod.ext hP hQ, rfl⟩
      rintro (h | h)
      exacts [hx₁ ((h₁ x hx).2 h), hx₂ ((h₂ x hx).2 h)]

/-- 凸集合 K の点 x で M₁ ≧ 0，M₂ > 0，点 y で M₁ > 0 なら，線分 xy 上の x の近くに，M₁ > 0，M₂ > 0 と
なる点がある。 -/
theorem exists_pos_pos {K : Set Plane} (hK : Convex ℝ K) {M₁ M₂ : Plane →ᵃ[ℝ] ℝ} {x y : Plane}
    (hx : x ∈ K) (hy : y ∈ K) (hx₁ : 0 ≤ M₁ x) (hx₂ : 0 < M₂ x) (hy₁ : 0 < M₁ y) :
    ∃ z ∈ K, 0 < M₁ z ∧ 0 < M₂ z := by
  have hc : Continuous fun t : ℝ ↦ M₂ (AffineMap.lineMap x y t) :=
    M₂.continuous_of_finiteDimensional.comp AffineMap.lineMap_continuous
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < M₂ (AffineMap.lineMap x y t) :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt (by simpa using hx₂))
  obtain ⟨t, ht₂, ht0, ht1⟩ := (h0.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨AffineMap.lineMap x y t, hK.lineMap_mem hx hy ⟨ht0.le, ht1.le⟩, ?_, ht₂⟩
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  nlinarith [mul_pos ht0 hy₁, mul_nonneg (sub_nonneg.2 ht1.le) hx₁]

section Count

variable {K S₁ S₂ : Set Plane} {M₁ M₂ : Plane →ᵃ[ℝ] ℝ}

/-- S₁，S₂ がともに K の境界にある（K が直線 M₁ = 0，M₂ = 0 のそれぞれの片側にある）とき，残りは
つながっている。 -/
theorem card_components_of_edge_edge (hK : Convex ℝ K) (h₁ : ∀ x ∈ K, M₁ x = 0 ↔ x ∈ S₁)
    (h₂ : ∀ x ∈ K, M₂ x = 0 ↔ x ∈ S₂) (hM₁ : ∀ x ∈ K, 0 ≤ M₁ x) (hM₂ : ∀ x ∈ K, 0 ≤ M₂ x)
    (hp₁ : ∃ x ∈ K, 0 < M₁ x) (hp₂ : ∃ x ∈ K, 0 < M₂ x) :
    Nat.card (ConnectedComponents ↥(K \ (S₁ ∪ S₂))) = 1 := by
  rw [card_connectedComponents_diff hK h₁ h₂, Set.ncard_eq_one]
  refine ⟨(True, True), Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hx₁⟩ := hp₁
    obtain ⟨y, hy, hy₂⟩ := hp₂
    obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pos_pos hK hy hx (hM₁ y hy) hy₂ hx₁
    exact ⟨z, hz, hz₁.ne', hz₂.ne', by simp [hz₁, hz₂]⟩
  · rintro _ ⟨x, hx, hx₁, hx₂, rfl⟩
    simp [(hM₁ x hx).lt_of_ne' hx₁, (hM₂ x hx).lt_of_ne' hx₂]

/-- S₁ が K の境界にあり，K が直線 M₂ = 0 の両側に点をもつとき，残りは 2 つの部分に分かれる。 -/
theorem card_components_of_edge_diagonal (hK : Convex ℝ K) (h₁ : ∀ x ∈ K, M₁ x = 0 ↔ x ∈ S₁)
    (h₂ : ∀ x ∈ K, M₂ x = 0 ↔ x ∈ S₂) (hM₁ : ∀ x ∈ K, 0 ≤ M₁ x)
    (hp₁ : ∃ x ∈ K, 0 < M₁ x) (hp₂ : ∃ x ∈ K, 0 < M₂ x) (hn₂ : ∃ x ∈ K, M₂ x < 0) :
    Nat.card (ConnectedComponents ↥(K \ (S₁ ∪ S₂))) = 2 := by
  rw [card_connectedComponents_diff hK h₁ h₂, Set.ncard_eq_two]
  refine ⟨(True, True), (True, False), by simp, ?_⟩
  obtain ⟨x, hx, hx₁⟩ := hp₁
  obtain ⟨y, hy, hy₂⟩ := hp₂
  obtain ⟨w, hw, hw₂⟩ := hn₂
  ext s
  constructor
  · rintro ⟨z, hz, hz₁, hz₂, rfl⟩
    rcases lt_or_gt_of_ne hz₂ with h | h
    · right; simp [(hM₁ z hz).lt_of_ne' hz₁, h.le]
    · left; simp [(hM₁ z hz).lt_of_ne' hz₁, h]
  · rintro (rfl | rfl)
    · obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pos_pos hK hy hx (hM₁ y hy) hy₂ hx₁
      exact ⟨z, hz, hz₁.ne', hz₂.ne', by simp [hz₁, hz₂]⟩
    · obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pos_pos (M₂ := -M₂) hK hw hx (hM₁ w hw)
        (by simpa using hw₂) hx₁
      have hz₂' : M₂ z < 0 := by simpa using hz₂
      exact ⟨z, hz, hz₁.ne', hz₂'.ne, by simp [hz₁, hz₂'.le]⟩

/-- 凸集合 K で，直線 M₂ = 0 上の部分 S₂ が M₁ ≧ 0 の側にあり，M₁ = 0，M₂ > 0 となる点 a があるとき，
M₁ < 0 の側の点はすべて M₂ > 0 の側にある。 -/
theorem pos_of_neg (hK : Convex ℝ K) (h₂ : ∀ x ∈ K, M₂ x = 0 ↔ x ∈ S₂)
    (hS₂ : ∀ x ∈ S₂, 0 ≤ M₁ x) {a : Plane} (ha : a ∈ K) (ha₁ : M₁ a = 0) (ha₂ : 0 < M₂ a)
    {x : Plane} (hx : x ∈ K) (hx₁ : M₁ x < 0) : 0 < M₂ x := by
  by_contra! hx₂
  have hd : 0 < M₂ a - M₂ x := by linarith
  set t := M₂ a / (M₂ a - M₂ x) with ht
  have ht0 : 0 < t := div_pos ha₂ hd
  have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
  have hz : AffineMap.lineMap a x t ∈ K := hK.lineMap_mem ha hx ⟨ht0.le, ht1⟩
  have hz₂ : M₂ (AffineMap.lineMap a x t) = 0 := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, ht]
    field_simp
    ring
  have hz₁ := hS₂ _ ((h₂ _ hz).1 hz₂)
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, ha₁] at hz₁
  nlinarith [mul_pos ht0 (neg_pos.2 hx₁)]

/-- K が直線 M₁ = 0，M₂ = 0 のそれぞれの両側に点をもち，S₁，S₂ が内部で交わらない（S₂ は M₁ ≧ 0 の側，
S₁ は M₂ ≧ 0 の側にある）とき，残りは 3 つの部分に分かれる。 -/
theorem card_components_of_not_crossing (hK : Convex ℝ K) (h₁ : ∀ x ∈ K, M₁ x = 0 ↔ x ∈ S₁)
    (h₂ : ∀ x ∈ K, M₂ x = 0 ↔ x ∈ S₂) (hS₁K : S₁ ⊆ K) (hS₂K : S₂ ⊆ K)
    (hn₁ : ∃ x ∈ K, M₁ x < 0) (hn₂ : ∃ x ∈ K, M₂ x < 0)
    (hS₁ : ∀ x ∈ S₁, 0 ≤ M₂ x) (hS₂ : ∀ x ∈ S₂, 0 ≤ M₁ x)
    (hp₁ : ∃ x ∈ S₁, 0 < M₂ x) (hp₂ : ∃ x ∈ S₂, 0 < M₁ x) :
    Nat.card (ConnectedComponents ↥(K \ (S₁ ∪ S₂))) = 3 := by
  obtain ⟨a, ha, ha₂⟩ := hp₁
  obtain ⟨c, hc, hc₁⟩ := hp₂
  have ha₁ := (h₁ a (hS₁K ha)).2 ha
  have hc₂ := (h₂ c (hS₂K hc)).2 hc
  have key₁ : ∀ x ∈ K, M₁ x < 0 → 0 < M₂ x := fun x hx ↦
    pos_of_neg hK h₂ hS₂ (hS₁K ha) ha₁ ha₂ hx
  have key₂ : ∀ x ∈ K, M₂ x < 0 → 0 < M₁ x := fun x hx ↦
    pos_of_neg hK h₁ hS₁ (hS₂K hc) hc₂ hc₁ hx
  rw [card_connectedComponents_diff hK h₁ h₂, Set.ncard_eq_three]
  refine ⟨(True, True), (True, False), (False, True), by simp, by simp, by simp, ?_⟩
  ext s
  constructor
  · rintro ⟨z, hz, hz₁, hz₂, rfl⟩
    rcases lt_or_gt_of_ne hz₂ with h | h
    · right; left; simp [key₂ z hz h, h.le]
    · rcases lt_or_gt_of_ne hz₁ with h' | h'
      · right; right; simp [h, h'.le]
      · left; simp [h, h']
  · rintro (rfl | rfl | rfl)
    · obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pos_pos hK (hS₁K ha) (hS₂K hc) ha₁.ge ha₂ hc₁
      exact ⟨z, hz, hz₁.ne', hz₂.ne', by simp [hz₁, hz₂]⟩
    · obtain ⟨x, hx, hx₂⟩ := hn₂
      have := key₂ x hx hx₂
      exact ⟨x, hx, this.ne', hx₂.ne, by simp [this, hx₂.le]⟩
    · obtain ⟨x, hx, hx₁⟩ := hn₁
      have := key₁ x hx hx₁
      exact ⟨x, hx, hx₁.ne, this.ne', by simp [this, hx₁.le]⟩

/-- S₁，S₂ が内部で交わる（S₁ が直線 M₂ = 0 の両側に，S₂ が直線 M₁ = 0 の両側に点をもつ）とき，残りは
4 つの部分に分かれる。 -/
theorem card_components_of_crossing (hK : Convex ℝ K) (h₁ : ∀ x ∈ K, M₁ x = 0 ↔ x ∈ S₁)
    (h₂ : ∀ x ∈ K, M₂ x = 0 ↔ x ∈ S₂) (hS₁K : S₁ ⊆ K) (hS₂K : S₂ ⊆ K)
    (hp₁ : ∃ x ∈ S₁, 0 < M₂ x) (hn₁ : ∃ x ∈ S₁, M₂ x < 0)
    (hp₂ : ∃ x ∈ S₂, 0 < M₁ x) (hn₂ : ∃ x ∈ S₂, M₁ x < 0) :
    Nat.card (ConnectedComponents ↥(K \ (S₁ ∪ S₂))) = 4 := by
  obtain ⟨a, ha, ha₂⟩ := hp₁
  obtain ⟨b, hb, hb₂⟩ := hn₁
  obtain ⟨c, hc, hc₁⟩ := hp₂
  obtain ⟨d, hd, hd₁⟩ := hn₂
  have ha₁ := (h₁ a (hS₁K ha)).2 ha
  have hb₁ := (h₁ b (hS₁K hb)).2 hb
  rw [card_connectedComponents_diff hK h₁ h₂,
    show {s : Prop × Prop | ∃ x ∈ K, M₁ x ≠ 0 ∧ M₂ x ≠ 0 ∧ s = (0 < M₁ x, 0 < M₂ x)} =
      Set.univ from ?_]
  · simp [Set.ncard_univ]
  refine Set.eq_univ_of_forall fun ⟨P, Q⟩ ↦ ?_
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ]
  · obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pos_pos hK (hS₁K ha) (hS₂K hc) ha₁.ge ha₂ hc₁
    exact ⟨z, hz, hz₁.ne', hz₂.ne', by simp [hz₁, hz₂]⟩
  · obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pos_pos (M₂ := -M₂) hK (hS₁K hb) (hS₂K hc) hb₁.ge
      (by simpa using hb₂) hc₁
    have hz₂' : M₂ z < 0 := by simpa using hz₂
    exact ⟨z, hz, hz₁.ne', hz₂'.ne, by simp [hz₁, hz₂'.le]⟩
  · obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pos_pos (M₁ := -M₁) hK (hS₁K ha) (hS₂K hd)
      (by simp [ha₁]) ha₂ (by simpa using hd₁)
    have hz₁' : M₁ z < 0 := by simpa using hz₁
    exact ⟨z, hz, hz₁'.ne, hz₂.ne', by simp [hz₁'.le, hz₂]⟩
  · obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pos_pos (M₁ := -M₁) (M₂ := -M₂) hK (hS₁K hb) (hS₂K hd)
      (by simp [hb₁]) (by simpa using hb₂) (by simpa using hd₁)
    have hz₁' : M₁ z < 0 := by simpa using hz₁
    have hz₂' : M₂ z < 0 := by simpa using hz₂
    exact ⟨z, hz, hz₁'.ne, hz₂'.ne, by simp [hz₁'.le, hz₂'.le]⟩

end Count

/-! ### 正 n 角形の頂点の並び -/

/-- 直線 AB の式：ベクトル AB と AX の外積。X が直線 AB 上にあるとき 0 で，直線の両側で符号が変わる。 -/
noncomputable def lineForm (A B : Plane) : Plane →ᵃ[ℝ] ℝ :=
  ((B 0 - A 0) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap -
    (B 1 - A 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).toAffineMap +
    AffineMap.const ℝ Plane ((B 1 - A 1) * A 0 - (B 0 - A 0) * A 1)

/-- 直線 AB の式の成分表示。 -/
theorem lineForm_apply (A B X : Plane) :
    lineForm A B X = (B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0) := by
  simp [lineForm]
  ring

/-- 正 n 角形は円に内接し，頂点 V₀，V₁，…，V_{n-1} は円周上に一定の向きに並ぶ：i < j < k のとき，
外積 VᵢVⱼ × VᵢVₖ の符号はいつも同じ（向きの符号を ε とする）。 -/
theorem exists_circle {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane}
    (hV : IsRegularPolygon V) :
    ∃ (c : Plane) (r ε : ℝ), (∀ i, dist (V i) c = r) ∧
      ∀ i j k, i < j → j < k → 0 < ε * lineForm (V i) (V j) (V k) := by
  obtain ⟨c, hc⟩ := NyushiMath.exists_center_regularPolygon hn hV.1 hV.2.1 hV.2.2
  obtain ⟨z, c', hz, hre, him, h0, hrot⟩ :=
    NyushiMath.exists_rotation_regularPolygon hn hV.1 hV.2.1 hV.2.2
  set θ := 2 * Real.pi / n with hθ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  -- z = cos θ + iσ sin θ（σ = ±1）
  obtain ⟨σ, hσ, hzim⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ z.im = σ * Real.sin θ := by
    have hs : z.im ^ 2 = Real.sin θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hre] at hzsq
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  set w : ℂ := ⟨V 0 0, V 0 1⟩ - c' with hw
  have hw0 : 0 < w.re ^ 2 + w.im ^ 2 := by
    have : w ≠ 0 := sub_ne_zero.2 h0
    have := Complex.normSq_pos.2 this
    rw [Complex.normSq_apply] at this
    nlinarith
  have hpow : ∀ k : ℕ, z ^ k = ⟨Real.cos (k * θ), σ * Real.sin (k * θ)⟩ := by
    intro k
    induction k with
    | zero => apply Complex.ext <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      have hk : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by push_cast; ring
      apply Complex.ext
      · simp only [Complex.mul_re, hre, hzim, hk, Real.cos_add]
        linear_combination (-(Real.sin (k * θ) * Real.sin θ)) * hσ
      · simp only [Complex.mul_im, hre, hzim, hk, Real.sin_add]
        ring
  have hcoord : ∀ k : ℕ, ∀ hk : k < n, (⟨V ⟨k, hk⟩ 0, V ⟨k, hk⟩ 1⟩ : ℂ) - c' = z ^ k * w := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : (⟨0, hk⟩ : Fin n) = 0 := rfl
      rw [this, pow_zero, one_mul]
    | succ k ih =>
      intro hk
      have : (⟨k + 1, hk⟩ : Fin n) = ⟨k, by omega⟩ + 1 := by
        apply Fin.ext
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hk]
      rw [this, hrot, ih (by omega), pow_succ]
      ring
  have hx : ∀ i : Fin n, V i 0 =
      c'.re + (Real.cos (i * θ) * w.re - σ * Real.sin (i * θ) * w.im) := by
    intro i
    have := congrArg Complex.re (hcoord i i.isLt)
    rw [hpow] at this
    simp only [Complex.sub_re, Complex.mul_re] at this
    linarith
  have hy : ∀ i : Fin n, V i 1 =
      c'.im + (Real.cos (i * θ) * w.im + σ * Real.sin (i * θ) * w.re) := by
    intro i
    have := congrArg Complex.im (hcoord i i.isLt)
    rw [hpow] at this
    simp only [Complex.sub_im, Complex.mul_im] at this
    linarith
  refine ⟨c, _, σ, hc, fun i j k hij hjk ↦ ?_⟩
  -- 半角の正弦はすべて正
  have hsin : ∀ a b : Fin n, a < b → 0 < Real.sin ((b * θ - a * θ) / 2) := by
    intro a b hab
    have h1 : (a : ℝ) < b := by exact_mod_cast hab
    have h2 : (b : ℝ) < n := by exact_mod_cast b.isLt
    have h3 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
    have hθ0 : 0 < θ := by positivity
    have hθn : n * θ = 2 * Real.pi := by rw [hθ]; field_simp
    apply Real.sin_pos_of_pos_of_lt_pi
    · nlinarith
    · nlinarith
  have hS : Real.sin (j * θ - i * θ) + Real.sin (k * θ - j * θ) - Real.sin (k * θ - i * θ) =
      4 * (Real.sin ((j * θ - i * θ) / 2) * Real.sin ((k * θ - j * θ) / 2) *
        Real.sin ((k * θ - i * θ) / 2)) := by
    set a := (j * θ - i * θ) / 2 with ha
    set b := (k * θ - j * θ) / 2 with hb
    rw [show j * θ - i * θ = 2 * a by rw [ha]; ring, show k * θ - j * θ = 2 * b by rw [hb]; ring,
      show k * θ - i * θ = 2 * (a + b) by rw [ha, hb]; ring,
      show 2 * (a + b) / 2 = a + b by ring]
    simp only [Real.sin_two_mul, Real.sin_add, Real.cos_add]
    linear_combination (-2 * Real.sin a * Real.cos a) * Real.sin_sq_add_cos_sq b +
      (-2 * Real.sin b * Real.cos b) * Real.sin_sq_add_cos_sq a
  have hval : σ * lineForm (V i) (V j) (V k) = (w.re ^ 2 + w.im ^ 2) *
      (Real.sin (j * θ - i * θ) + Real.sin (k * θ - j * θ) - Real.sin (k * θ - i * θ)) := by
    rw [lineForm_apply, hx, hx, hx, hy, hy, hy, Real.sin_sub, Real.sin_sub, Real.sin_sub]
    linear_combination ((w.re ^ 2 + w.im ^ 2) *
      (Real.sin (j * θ) * Real.cos (i * θ) - Real.cos (j * θ) * Real.sin (i * θ) +
        (Real.sin (k * θ) * Real.cos (j * θ) - Real.cos (k * θ) * Real.sin (j * θ)) -
        (Real.sin (k * θ) * Real.cos (i * θ) - Real.cos (k * θ) * Real.sin (i * θ)))) * hσ
  rw [hval, hS]
  have := hsin i j hij
  have := hsin j k hjk
  have := hsin i k (hij.trans hjk)
  positivity

/-- 円の弦 AB を延ばした直線上の点のうち，円の周と内部にあるものは，弦 AB 上にある。 -/
theorem mem_segment_of_lineForm_eq_zero {A B X c : Plane} {r : ℝ} (hA : dist A c = r)
    (hB : dist B c = r) (hX : dist X c ≤ r) (hAB : A ≠ B) (h : lineForm A B X = 0) :
    X ∈ segment ℝ A B := by
  rw [lineForm_apply] at h
  refine mem_segment_iff_wbtw.2 (Collinear.wbtw_of_dist_eq_of_dist_le ?_ hA hX hB hAB)
  rw [NyushiMath.collinear_iff_cross_eq_zero_fin_two]
  linarith

/-- 両端の頂点の番号が a < b である線分（辺または対角線）の番号の組 (a, b) 全体。 -/
def chords (n : ℕ) : Finset (Fin n × Fin n) := {e | e.1 < e.2}

/-- 辺の番号の組：(a, a + 1) と (0, n - 1)。 -/
def edges (n : ℕ) : Finset (Fin n × Fin n) :=
  {e ∈ chords n | (e.2 : ℕ) = e.1 + 1 ∨ ((e.1 : ℕ) = 0 ∧ (e.2 : ℕ) + 1 = n)}

/-- 2 本の線分 e，f が K の内部で交わる番号の条件：e，f の端点の番号が交互に並ぶ。 -/
def Crosses {n : ℕ} (e f : Fin n × Fin n) : Prop :=
  (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

/-- 番号の組 e に対応する線分。 -/
def seg {n : ℕ} (V : Fin n → Plane) (e : Fin n × Fin n) : Set Plane := segment ℝ (V e.1) (V e.2)

/-- 頂点は K の点である。 -/
theorem vertex_mem {n : ℕ} (V : Fin n → Plane) (i : Fin n) : V i ∈ K V :=
  subset_convexHull ℝ _ (Set.mem_range_self i)

/-- 辺・対角線は K に含まれる。 -/
theorem seg_subset {n : ℕ} (V : Fin n → Plane) (e : Fin n × Fin n) : seg V e ⊆ K V :=
  (convex_convexHull ℝ _).segment_subset (vertex_mem V _) (vertex_mem V _)

/-- すべての頂点が直線 M = 0 の片側（直線上を含む）にあれば，K 全体がその側にある。 -/
theorem nonneg_of_vertex {n : ℕ} {V : Fin n → Plane} {M : Plane →ᵃ[ℝ] ℝ}
    (h : ∀ i, 0 ≤ M (V i)) : ∀ x ∈ K V, 0 ≤ M x := fun _ hx ↦
  convexHull_min (Set.range_subset_iff.2 h) ((convex_Ici (0 : ℝ)).affine_preimage M) hx

section Vertices

variable {n : ℕ} [NeZero n] {V : Fin n → Plane}

/-- 線分 VₐV_b（a < b）を延ばした直線 M = 0 は K と線分 VₐV_b で交わり，番号が a と b の間にある頂点と
それ以外の頂点は，この直線の反対側にある。 -/
theorem exists_line (hn : 3 ≤ n) (hV : IsRegularPolygon V) {e : Fin n × Fin n}
    (he : e ∈ chords n) :
    ∃ M : Plane →ᵃ[ℝ] ℝ, (∀ x ∈ K V, M x = 0 ↔ x ∈ seg V e) ∧
      (∀ k, k < e.1 ∨ e.2 < k → 0 < M (V k)) ∧ ∀ k, e.1 < k → k < e.2 → M (V k) < 0 := by
  obtain ⟨c, r, ε, hc, hpos⟩ := exists_circle hn hV
  obtain ⟨a, b⟩ := e
  have hab : a < b := by simpa [chords] using he
  have hout : ∀ k, k < a ∨ b < k → 0 < ε * lineForm (V a) (V b) (V k) := by
    rintro k (h | h)
    · have := hpos k a b h hab
      rw [lineForm_apply] at this ⊢
      linarith
    · exact hpos a b k hab h
  have hin : ∀ k, a < k → k < b → ε * lineForm (V a) (V b) (V k) < 0 := by
    intro k h h'
    have := hpos a k b h h'
    rw [lineForm_apply] at this ⊢
    linarith
  -- a，b 以外の頂点があるので，ε ≠ 0，Vₐ ≠ V_b
  obtain ⟨k, hk⟩ : ∃ k, ε * lineForm (V a) (V b) (V k) ≠ 0 := by
    obtain ⟨k, hka, hkb⟩ : ∃ k : Fin n, k ≠ a ∧ k ≠ b := by
      have : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact Finset.card_le_two.trans_lt hn
      obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      exact ⟨k, by simpa using hk.2⟩
    refine ⟨k, ?_⟩
    rcases lt_or_gt_of_ne hka with h | h
    · exact (hout k (.inl h)).ne'
    · rcases lt_or_gt_of_ne hkb with h' | h'
      exacts [(hin k h h').ne, (hout k (.inr h')).ne']
  have hε : ε ≠ 0 := left_ne_zero_of_mul hk
  have hne : V a ≠ V b := by
    intro h
    apply right_ne_zero_of_mul hk
    rw [lineForm_apply, h]
    ring
  refine ⟨ε • lineForm (V a) (V b), fun x hx ↦ ?_, hout, hin⟩
  have hxc : dist x c ≤ r := by
    have : K V ⊆ Metric.closedBall c r :=
      convexHull_min (Set.range_subset_iff.2 fun i ↦ (hc i).le) (convex_closedBall c r)
    exact this hx
  constructor
  · intro h
    exact mem_segment_of_lineForm_eq_zero (hc a) (hc b) hxc hne
      ((mul_eq_zero.1 h).resolve_left hε)
  · intro h
    rw [seg, segment_eq_image_lineMap] at h
    obtain ⟨t, -, rfl⟩ := h
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lineForm_apply]
    ring

/-- 異なる番号の組には異なる線分が対応する。 -/
theorem seg_injOn (hn : 3 ≤ n) (hV : IsRegularPolygon V) :
    Set.InjOn (seg V) (chords n : Set (Fin n × Fin n)) := by
  -- 線分 e 上の頂点は e の端点だけ
  have key : ∀ e ∈ chords n, ∀ k, V k ∈ seg V e → k = e.1 ∨ k = e.2 := by
    intro e he k hk
    obtain ⟨M, h0, hout, hin⟩ := exists_line hn hV he
    have h := (h0 _ (vertex_mem V k)).2 hk
    by_contra! hne
    rcases lt_or_gt_of_ne hne.1 with h' | h'
    · exact (hout k (.inl h')).ne' h
    · rcases lt_or_gt_of_ne hne.2 with h'' | h''
      exacts [(hin k h' h'').ne h, (hout k (.inr h'')).ne' h]
  intro e he f hf h
  have h1 := key f hf e.1 (h ▸ left_mem_segment ℝ _ _)
  have h2 := key f hf e.2 (h ▸ right_mem_segment ℝ _ _)
  have he' : e.1 < e.2 := by simpa [chords] using he
  have hf' : f.1 < f.2 := by simpa [chords] using hf
  ext <;> omega

/-- 辺：直線 M = 0 を適当な向きにとると，K は M ≧ 0 の側にある。 -/
theorem exists_line_of_edge (hn : 3 ≤ n) (hV : IsRegularPolygon V) {e : Fin n × Fin n}
    (he : e ∈ edges n) :
    ∃ M : Plane →ᵃ[ℝ] ℝ, (∀ x ∈ K V, M x = 0 ↔ x ∈ seg V e) ∧ (∀ x ∈ K V, 0 ≤ M x) ∧
      ∃ x ∈ K V, 0 < M x := by
  obtain ⟨he, hedge⟩ := Finset.mem_filter.1 he
  obtain ⟨M, h0, hout, hin⟩ := exists_line hn hV he
  have he' : e.1 < e.2 := by simpa [chords] using he
  have ha : M (V e.1) = 0 := (h0 _ (vertex_mem V _)).2 (left_mem_segment ℝ _ _)
  have hb : M (V e.2) = 0 := (h0 _ (vertex_mem V _)).2 (right_mem_segment ℝ _ _)
  rcases hedge with h | ⟨h, h'⟩
  · refine ⟨M, h0, nonneg_of_vertex fun k ↦ ?_, ?_⟩
    · by_cases hka : k = e.1
      · rw [hka, ha]
      by_cases hkb : k = e.2
      · rw [hkb, hb]
      exact (hout k (by omega)).le
    · by_cases h1 : (e.1 : ℕ) = 0
      · exact ⟨_, vertex_mem V ⟨n - 1, by omega⟩, hout _ (.inr (Fin.lt_def.2 (by simp; omega)))⟩
      · exact ⟨_, vertex_mem V ⟨0, by omega⟩,
          hout _ (.inl (Fin.lt_def.2 (show 0 < (e.1 : ℕ) by omega)))⟩
  · refine ⟨-M, fun x hx ↦ by simpa using h0 x hx, nonneg_of_vertex fun k ↦ ?_, ?_⟩
    · by_cases hka : k = e.1
      · simp [hka, ha]
      by_cases hkb : k = e.2
      · simp [hkb, hb]
      simpa using (hin k (by omega) (by omega)).le
    · refine ⟨_, vertex_mem V ⟨1, by omega⟩, ?_⟩
      simpa using hin ⟨1, by omega⟩ (Fin.lt_def.2 (show (e.1 : ℕ) < 1 by omega))
        (Fin.lt_def.2 (show 1 < (e.2 : ℕ) by omega))

omit [NeZero n] in
/-- 対角線：直線 M = 0 の両側に頂点がある。 -/
theorem exists_vertex_of_diagonal {e : Fin n × Fin n} (he : e ∈ chords n) (he' : e ∉ edges n) :
    (∃ k, k < e.1 ∨ e.2 < k) ∧ ∃ k, e.1 < k ∧ k < e.2 := by
  have hlt : e.1 < e.2 := by simpa [chords] using he
  have hne : ¬((e.2 : ℕ) = e.1 + 1 ∨ ((e.1 : ℕ) = 0 ∧ (e.2 : ℕ) + 1 = n)) := fun h ↦
    he' (Finset.mem_filter.2 ⟨he, h⟩)
  refine ⟨?_, ⟨e.1 + 1, by omega⟩, Fin.lt_def.2 (by simp), Fin.lt_def.2 (by simp; omega)⟩
  by_cases h : (e.1 : ℕ) = 0
  · exact ⟨⟨n - 1, by omega⟩, .inr (Fin.lt_def.2 (by simp; omega))⟩
  · exact ⟨⟨0, by omega⟩, .inl (Fin.lt_def.2 (show 0 < (e.1 : ℕ) by omega))⟩

/-- 内部で交わらない 2 本の対角線 e，f：e を延ばした直線 M = 0 を適当な向きにとると，f は M ≧ 0 の側に
あり，M > 0 となる f の端点がある。また，M < 0 となる頂点もある。 -/
theorem exists_line_of_not_crosses (hn : 3 ≤ n) (hV : IsRegularPolygon V) {e f : Fin n × Fin n}
    (he : e ∈ chords n) (he' : e ∉ edges n) (hf : f ∈ chords n) (hef : e ≠ f)
    (hc : ¬Crosses e f) :
    ∃ M : Plane →ᵃ[ℝ] ℝ, (∀ x ∈ K V, M x = 0 ↔ x ∈ seg V e) ∧ (∀ x ∈ seg V f, 0 ≤ M x) ∧
      (∃ x ∈ seg V f, 0 < M x) ∧ ∃ x ∈ K V, M x < 0 := by
  obtain ⟨M, h0, hout, hin⟩ := exists_line hn hV he
  have ha : M (V e.1) = 0 := (h0 _ (vertex_mem V _)).2 (left_mem_segment ℝ _ _)
  have hb : M (V e.2) = 0 := (h0 _ (vertex_mem V _)).2 (right_mem_segment ℝ _ _)
  have hlt : e.1 < e.2 := by simpa [chords] using he
  have hlt' : f.1 < f.2 := by simpa [chords] using hf
  obtain ⟨⟨k, hk⟩, l, hl, hl'⟩ := exists_vertex_of_diagonal he he'
  have hne : f.1 ≠ e.1 ∨ f.2 ≠ e.2 := by
    by_contra! h
    exact hef (Prod.ext h.1.symm h.2.symm)
  have hseg : ∀ N : Plane →ᵃ[ℝ] ℝ, 0 ≤ N (V f.1) → 0 ≤ N (V f.2) → ∀ x ∈ seg V f, 0 ≤ N x :=
    fun N h h' x hx ↦ ((convex_Ici (0 : ℝ)).affine_preimage N).segment_subset h h' hx
  have hfl : V f.1 ∈ seg V f := left_mem_segment ℝ _ _
  have hfr : V f.2 ∈ seg V f := right_mem_segment ℝ _ _
  simp only [Crosses, not_or, not_and, not_lt] at hc
  -- f の端点の番号がともに e.1 以上 e.2 以下か，ともにその外（端を含む）か
  by_cases h : e.1 ≤ f.1 ∧ f.2 ≤ e.2
  · have hle : ∀ j, e.1 ≤ j → j ≤ e.2 → M (V j) ≤ 0 := by
      intro j h1 h2
      rcases h1.eq_or_lt with h1 | h1
      · rw [← h1, ha]
      rcases h2.eq_or_lt with h2 | h2
      · rw [h2, hb]
      exact (hin j h1 h2).le
    refine ⟨-M, fun x hx ↦ by simpa using h0 x hx,
      hseg _ (by simpa using hle f.1 h.1 (by omega)) (by simpa using hle f.2 (by omega) h.2), ?_,
      _, vertex_mem V k, by simpa using hout k hk⟩
    by_cases h1 : f.1 = e.1
    · exact ⟨_, hfr, by simpa using hin f.2 (by omega) (by omega)⟩
    · exact ⟨_, hfl, by simpa using hin f.1 (by omega) (by omega)⟩
  · have hge : ∀ j, j ≤ e.1 ∨ e.2 ≤ j → 0 ≤ M (V j) := by
      rintro j (h1 | h1)
      · rcases h1.eq_or_lt with h1 | h1
        · rw [h1, ha]
        exact (hout j (.inl h1)).le
      · rcases h1.eq_or_lt with h1 | h1
        · rw [← h1, hb]
        exact (hout j (.inr h1)).le
    refine ⟨M, h0, hseg _ (hge f.1 (by omega)) (hge f.2 (by omega)), ?_, _, vertex_mem V l,
      hin l hl hl'⟩
    by_cases h1 : f.1 < e.1 ∨ e.2 < f.1
    · exact ⟨_, hfl, hout f.1 h1⟩
    · exact ⟨_, hfr, hout f.2 (by omega)⟩

omit [NeZero n] in
/-- 2 本の線分 e，f を選んだときの断片の個数は，K から 2 つの線分を除いた残りの連結成分の個数。 -/
theorem pieces_pair (V : Fin n → Plane) (e f : Fin n × Fin n) :
    pieces V {seg V e, seg V f} =
      Nat.card (ConnectedComponents ↥(K V \ (seg V e ∪ seg V f))) := by
  have : (⋃ ℓ ∈ ({seg V e, seg V f} : Finset (Set Plane)), ℓ) = seg V e ∪ seg V f := by
    ext x; simp
  rw [pieces, this]

/-- 2 本とも辺なら k = 1。 -/
theorem pieces_of_edge_edge (hn : 3 ≤ n) (hV : IsRegularPolygon V) {e f : Fin n × Fin n}
    (he : e ∈ edges n) (hf : f ∈ edges n) : pieces V {seg V e, seg V f} = 1 := by
  obtain ⟨M₁, h₁, hM₁, hp₁⟩ := exists_line_of_edge hn hV he
  obtain ⟨M₂, h₂, hM₂, hp₂⟩ := exists_line_of_edge hn hV hf
  rw [pieces_pair]
  exact card_components_of_edge_edge (convex_convexHull ℝ _) h₁ h₂ hM₁ hM₂ hp₁ hp₂

/-- 辺と対角線が 1 本ずつなら k = 2。 -/
theorem pieces_of_edge_diagonal (hn : 3 ≤ n) (hV : IsRegularPolygon V) {e f : Fin n × Fin n}
    (he : e ∈ edges n) (hf : f ∈ chords n) (hf' : f ∉ edges n) :
    pieces V {seg V e, seg V f} = 2 := by
  obtain ⟨M₁, h₁, hM₁, hp₁⟩ := exists_line_of_edge hn hV he
  obtain ⟨M₂, h₂, hout, hin⟩ := exists_line hn hV hf
  obtain ⟨⟨k, hk⟩, l, hl, hl'⟩ := exists_vertex_of_diagonal hf hf'
  rw [pieces_pair]
  exact card_components_of_edge_diagonal (convex_convexHull ℝ _) h₁ h₂ hM₁ hp₁
    ⟨_, vertex_mem V k, hout k hk⟩ ⟨_, vertex_mem V l, hin l hl hl'⟩

/-- 2 本とも対角線で，K の内部で交わらないなら k = 3。 -/
theorem pieces_of_not_crosses (hn : 3 ≤ n) (hV : IsRegularPolygon V) {e f : Fin n × Fin n}
    (he : e ∈ chords n) (he' : e ∉ edges n) (hf : f ∈ chords n) (hf' : f ∉ edges n)
    (hef : e ≠ f) (hc : ¬Crosses e f) : pieces V {seg V e, seg V f} = 3 := by
  obtain ⟨M₁, h₁, hS₂, hp₂, hn₁⟩ := exists_line_of_not_crosses hn hV he he' hf hef hc
  obtain ⟨M₂, h₂, hS₁, hp₁, hn₂⟩ := exists_line_of_not_crosses hn hV hf hf' he hef.symm
    fun h ↦ hc h.symm
  rw [pieces_pair]
  exact card_components_of_not_crossing (convex_convexHull ℝ _) h₁ h₂ (seg_subset V e)
    (seg_subset V f) hn₁ hn₂ hS₁ hS₂ hp₁ hp₂

/-- 2 本が K の内部で交わるなら k = 4。 -/
theorem pieces_of_crosses (hn : 3 ≤ n) (hV : IsRegularPolygon V) {e f : Fin n × Fin n}
    (he : e ∈ chords n) (hf : f ∈ chords n) (hc : Crosses e f) :
    pieces V {seg V e, seg V f} = 4 := by
  have key : ∀ {e f : Fin n × Fin n}, e ∈ chords n → f ∈ chords n → Crosses e f →
      ∃ M : Plane →ᵃ[ℝ] ℝ, (∀ x ∈ K V, M x = 0 ↔ x ∈ seg V e) ∧
        (∃ x ∈ seg V f, 0 < M x) ∧ ∃ x ∈ seg V f, M x < 0 := by
    intro e f he hf hc
    obtain ⟨M, h0, hout, hin⟩ := exists_line hn hV he
    have hfl : V f.1 ∈ seg V f := left_mem_segment ℝ _ _
    have hfr : V f.2 ∈ seg V f := right_mem_segment ℝ _ _
    rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨M, h0, ⟨_, hfr, hout _ (.inr h3)⟩, _, hfl, hin _ h1 h2⟩
    · exact ⟨M, h0, ⟨_, hfl, hout _ (.inl h1)⟩, _, hfr, hin _ h2 h3⟩
  obtain ⟨M₁, h₁, hp₂, hn₂⟩ := key he hf hc
  obtain ⟨M₂, h₂, hp₁, hn₁⟩ := key hf he hc.symm
  rw [pieces_pair]
  exact card_components_of_crossing (convex_convexHull ℝ _) h₁ h₂ (seg_subset V e)
    (seg_subset V f) hp₁ hn₁ hp₂ hn₂

end Vertices

/-! ### 選び方の数え上げ -/

/-- n 個から k 個を選んで小さい順に並べたものは ₙCₖ 通り。 -/
theorem card_orderEmbedding (k n : ℕ) : Fintype.card (Fin k ↪o Fin n) = n.choose k := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr Set.powersetCard.ofFinEmbEquiv,
    Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- 線分の総数は，n 個の頂点から端点となる 2 点を選ぶ ₙC₂。 -/
theorem card_chords (n : ℕ) : (chords n).card = n.choose 2 := by
  rw [← card_orderEmbedding 2 n, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun φ _ ↦ (φ 0, φ 1)) (fun φ _ ↦ ?_) (fun φ _ ψ _ h ↦ ?_)
    fun e he ↦ ?_
  · simp [chords]
  · obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h
    ext i
    fin_cases i
    exacts [congrArg Fin.val h0, congrArg Fin.val h1]
  · have he' : e.1 < e.2 := by simpa [chords] using he
    exact ⟨OrderEmbedding.ofStrictMono ![e.1, e.2]
      (Fin.strictMono_iff_lt_succ.2 (by simpa using he')), Finset.mem_univ _, rfl⟩

/-- 正 n 角形の辺は n 本。 -/
theorem card_edges {n : ℕ} (hn : 3 ≤ n) : (edges n).card = n := by
  refine Eq.trans (Eq.symm ?_) (Finset.card_fin n)
  refine Finset.card_bij (fun i _ ↦ if h : (i : ℕ) + 1 < n then (i, ⟨i + 1, h⟩)
    else (⟨0, by omega⟩, i)) (fun i _ ↦ ?_) (fun i _ j _ h ↦ ?_) fun e he ↦ ?_
  · have := i.isLt
    split_ifs
    · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Fin.lt_def.2 (Nat.lt_succ_self _)⟩, .inl rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Fin.lt_def.2 (show 0 < (i : ℕ) by omega)⟩, .inr ⟨rfl, show (i : ℕ) + 1 = n by omega⟩⟩
  · have := i.isLt
    have := j.isLt
    split_ifs at h <;> simp only [Prod.ext_iff, Fin.ext_iff] at h ⊢ <;> omega
  · simp only [edges, chords, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at he
    have := e.2.isLt
    rcases he.2 with h | h
    · refine ⟨e.1, Finset.mem_univ _, ?_⟩
      rw [dite_eq_left (by omega)]
      exact Prod.ext rfl (Fin.ext h.symm)
    · refine ⟨e.2, Finset.mem_univ _, ?_⟩
      rw [dite_eq_right (by omega)]
      exact Prod.ext (Fin.ext h.1.symm) rfl

section Counting

variable {n : ℕ} [NeZero n] {V : Fin n → Plane}

omit [NeZero n] in
/-- A は，番号の組 (a, b)（a < b）に対応する線分の全体である。 -/
theorem A_eq (V : Fin n → Plane) : A V = (chords n).image (seg V) := by
  classical
  ext ℓ
  simp only [A, chords, seg, Finset.mem_image, Finset.mem_offDiag, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases lt_or_gt_of_ne he with h | h
    · exact ⟨e, h, rfl⟩
    · exact ⟨e.swap, h, segment_symm ℝ _ _⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he.ne, rfl⟩

/-- 線分の番号の組から 2 つを選ぶ選び方 t に，A から 2 つの線分を選ぶ選び方を対応させると 1 対 1。 -/
theorem image_seg_injOn (hn : 3 ≤ n) (hV : IsRegularPolygon V) :
    Set.InjOn (fun t : Finset (Fin n × Fin n) ↦ t.image (seg V))
      ((chords n).powersetCard 2 : Set (Finset (Fin n × Fin n))) := by
  intro s hs t ht h
  have hs' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 hs)).1
  have ht' := (Finset.mem_powersetCard.1 (Finset.mem_coe.1 ht)).1
  have h' : seg V '' (s : Set (Fin n × Fin n)) = seg V '' t := by
    simpa using congrArg (fun u : Finset (Set Plane) ↦ (u : Set (Set Plane))) h
  exact Finset.coe_injective
    (((seg_injOn hn hV).image_eq_image_iff (by exact_mod_cast hs') (by exact_mod_cast ht')).1 h')

/-- A から異なる 2 つの線分を選ぶ選び方の全体は，番号の組で表した選び方の全体に対応する。 -/
theorem choices_eq (hn : 3 ≤ n) (hV : IsRegularPolygon V) :
    choices V = ((chords n).powersetCard 2).image fun t ↦ t.image (seg V) := by
  classical
  ext s
  simp only [choices, A_eq, Finset.mem_image, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hs, hc⟩
    obtain ⟨t, ht, rfl⟩ := Finset.subset_image_iff.1 hs
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    rwa [Finset.card_image_of_injOn ((seg_injOn hn hV).mono (by exact_mod_cast ht))] at hc
  · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
    exact ⟨Finset.image_subset_image ht, by
      rwa [Finset.card_image_of_injOn ((seg_injOn hn hV).mono (by exact_mod_cast ht))]⟩

/-- 番号の組で表した選び方のうち，断片の個数が k であるもの。 -/
noncomputable def chosen (V : Fin n → Plane) (k : ℕ) : Finset (Finset (Fin n × Fin n)) :=
  {t ∈ (chords n).powersetCard 2 | pieces V (t.image (seg V)) = k}

/-- 断片の個数が k となる選び方の個数は，番号の組で数えてよい。 -/
theorem card_filter_pieces (hn : 3 ≤ n) (hV : IsRegularPolygon V) (k : ℕ) :
    ((choices V).filter fun s ↦ pieces V s = k).card = (chosen V k).card := by
  classical
  rw [choices_eq hn hV, Finset.filter_image, Finset.card_image_of_injOn]
  · rfl
  · exact (image_seg_injOn hn hV).mono (by exact_mod_cast Finset.filter_subset _ _)

omit [NeZero n] in
/-- 断片の個数が k である選び方は，異なる 2 本の線分 e，f で，その断片の個数が k であるもの。 -/
theorem mem_chosen_iff {k : ℕ} {t : Finset (Fin n × Fin n)} :
    t ∈ chosen V k ↔ ∃ e ∈ chords n, ∃ f ∈ chords n, e ≠ f ∧ t = {e, f} ∧
      pieces V {seg V e, seg V f} = k := by
  classical
  simp only [chosen, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_two]
  constructor
  · rintro ⟨⟨ht, e, f, hef, rfl⟩, hk⟩
    exact ⟨e, ht (by simp), f, ht (by simp), hef, rfl, by simpa using hk⟩
  · rintro ⟨e, he, f, hf, hef, rfl, hk⟩
    exact ⟨⟨by simp [Finset.insert_subset_iff, he, hf], e, f, hef, rfl⟩, by simpa using hk⟩

omit [NeZero n] in
/-- 内部で交わる 2 本はともに対角線である。 -/
theorem notMem_edges_of_crosses {e f : Fin n × Fin n} (hc : Crosses e f) : e ∉ edges n := by
  simp only [edges, Finset.mem_filter, not_and, not_or]
  have := f.2.isLt
  rcases hc with h | h <;> intro _ <;> constructor <;> omega

/-- 異なる 2 本の線分の断片の個数は，次の 4 つの場合のどれか。 -/
theorem pieces_cases (hn : 3 ≤ n) (hV : IsRegularPolygon V) {e f : Fin n × Fin n}
    (he : e ∈ chords n) (hf : f ∈ chords n) (hef : e ≠ f) :
    (e ∈ edges n ∧ f ∈ edges n ∧ pieces V {seg V e, seg V f} = 1) ∨
      ((e ∈ edges n ∧ f ∉ edges n ∨ f ∈ edges n ∧ e ∉ edges n) ∧
        pieces V {seg V e, seg V f} = 2) ∨
      (¬Crosses e f ∧ pieces V {seg V e, seg V f} = 3) ∨
      (Crosses e f ∧ pieces V {seg V e, seg V f} = 4) := by
  by_cases he' : e ∈ edges n <;> by_cases hf' : f ∈ edges n
  · exact .inl ⟨he', hf', pieces_of_edge_edge hn hV he' hf'⟩
  · exact .inr (.inl ⟨.inl ⟨he', hf'⟩, pieces_of_edge_diagonal hn hV he' hf hf'⟩)
  · refine .inr (.inl ⟨.inr ⟨hf', he'⟩, ?_⟩)
    rw [Finset.pair_comm]
    exact pieces_of_edge_diagonal hn hV hf' he he'
  · by_cases hc : Crosses e f
    · exact .inr (.inr (.inr ⟨hc, pieces_of_crosses hn hV he hf hc⟩))
    · exact .inr (.inr (.inl ⟨hc, pieces_of_not_crosses hn hV he he' hf hf' hef hc⟩))

/-- k = 1 となるのは 2 本とも辺のときに限るので，ₙC₂ 通り。 -/
theorem card_chosen_one (hn : 3 ≤ n) (hV : IsRegularPolygon V) :
    (chosen V 1).card = n.choose 2 := by
  rw [show chosen V 1 = (edges n).powersetCard 2 from ?_, Finset.card_powersetCard, card_edges hn]
  ext t
  rw [mem_chosen_iff, Finset.mem_powersetCard, Finset.card_eq_two]
  constructor
  · rintro ⟨e, he, f, hf, hef, rfl, hk⟩
    rcases pieces_cases hn hV he hf hef with h | h | h | h
    · exact ⟨by simp [Finset.insert_subset_iff, h.1, h.2.1], e, f, hef, rfl⟩
    all_goals omega
  · rintro ⟨ht, e, f, hef, rfl⟩
    have he : e ∈ edges n := ht (by simp)
    have hf : f ∈ edges n := ht (by simp)
    exact ⟨e, (Finset.mem_filter.1 he).1, f, (Finset.mem_filter.1 hf).1, hef, rfl,
      pieces_of_edge_edge hn hV he hf⟩

/-- k = 2 となるのは辺と対角線が 1 本ずつのときなので，線分の総数を N として n(N - n) 通り。 -/
theorem card_chosen_two (hn : 3 ≤ n) (hV : IsRegularPolygon V) :
    (chosen V 2).card = n * (chords n \ edges n).card := by
  rw [show chosen V 2 = (edges n ×ˢ (chords n \ edges n)).image fun q ↦ {q.1, q.2} from ?_,
    Finset.card_image_of_injOn, Finset.card_product, card_edges hn]
  · rintro ⟨e, f⟩ h ⟨e', f'⟩ h' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sdiff] at h h'
    replace heq : ({e, f} : Finset (Fin n × Fin n)) = {e', f'} := heq
    have h1 : e ∈ ({e', f'} : Finset (Fin n × Fin n)) := heq ▸ by simp
    have h2 : f ∈ ({e', f'} : Finset (Fin n × Fin n)) := heq ▸ by simp
    rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    refine Prod.ext (h1.resolve_right ?_) (h2.resolve_left ?_)
    · rintro rfl; exact h'.2.2 h.1
    · rintro rfl; exact h.2.2 h'.1
  · ext t
    simp only [mem_chosen_iff, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff]
    constructor
    · rintro ⟨e, he, f, hf, hef, rfl, hk⟩
      rcases pieces_cases hn hV he hf hef with h | ⟨h | h, -⟩ | h | h
      · omega
      · exact ⟨(e, f), ⟨h.1, hf, h.2⟩, rfl⟩
      · exact ⟨(f, e), ⟨h.1, he, h.2⟩, Finset.pair_comm _ _⟩
      all_goals omega
    · rintro ⟨⟨e, f⟩, ⟨he, hf, hf'⟩, rfl⟩
      exact ⟨e, (Finset.mem_filter.1 he).1, f, hf, fun h ↦ hf' (h ▸ he), rfl,
        pieces_of_edge_diagonal hn hV he hf hf'⟩

/-- k = 4 となるのは対角線 2 本が内部で交わるときに限り，そのような 2 本は端点となる 4 頂点を選ぶごとに
ちょうど 1 組できるので，ₙC₄ 通り。 -/
theorem card_chosen_four (hn : 3 ≤ n) (hV : IsRegularPolygon V) :
    (chosen V 4).card = n.choose 4 := by
  rw [← card_orderEmbedding 4 n, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun φ _ ↦ {(φ 0, φ 2), (φ 1, φ 3)}) (fun φ _ ↦ ?_)
    (fun φ _ ψ _ h ↦ ?_) fun t ht ↦ ?_
  · have h01 : φ 0 < φ 1 := φ.strictMono (by decide)
    have h12 : φ 1 < φ 2 := φ.strictMono (by decide)
    have h23 : φ 2 < φ 3 := φ.strictMono (by decide)
    have he : (φ 0, φ 2) ∈ chords n := by simp [chords]
    have hf : (φ 1, φ 3) ∈ chords n := by simp [chords]
    exact mem_chosen_iff.2 ⟨_, he, _, hf, fun h ↦ h01.ne (Prod.ext_iff.1 h).1, rfl,
      pieces_of_crosses hn hV he hf (.inl ⟨h01, h12, h23⟩)⟩
  · have h01 : φ 0 < φ 1 := φ.strictMono (by decide)
    have h01' : ψ 0 < ψ 1 := ψ.strictMono (by decide)
    have h1 : (φ 0, φ 2) ∈ ({(ψ 0, ψ 2), (ψ 1, ψ 3)} : Finset (Fin n × Fin n)) := h ▸ by simp
    have h2 : (φ 1, φ 3) ∈ ({(ψ 0, ψ 2), (ψ 1, ψ 3)} : Finset (Fin n × Fin n)) := h ▸ by simp
    have h3 : (ψ 0, ψ 2) ∈ ({(φ 0, φ 2), (φ 1, φ 3)} : Finset (Fin n × Fin n)) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff] at h1 h2 h3
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  · obtain ⟨e, he, f, hf, hef, rfl, hk⟩ := mem_chosen_iff.1 ht
    have hmk : ∀ e f : Fin n × Fin n, e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2 →
        ∃ φ : Fin 4 ↪o Fin n, ({(φ 0, φ 2), (φ 1, φ 3)} : Finset (Fin n × Fin n)) = {e, f} :=
      fun e f h ↦ ⟨OrderEmbedding.ofStrictMono ![e.1, f.1, e.2, f.2]
        (Fin.strictMono_iff_lt_succ.2 (by
          intro i
          fin_cases i
          exacts [h.1, h.2.1, h.2.2])), rfl⟩
    rcases pieces_cases hn hV he hf hef with h | h | h | ⟨h | h, -⟩
    · omega
    · omega
    · omega
    · obtain ⟨φ, hφ⟩ := hmk e f h
      exact ⟨φ, Finset.mem_univ _, hφ⟩
    · obtain ⟨φ, hφ⟩ := hmk f e h
      exact ⟨φ, Finset.mem_univ _, hφ.trans (Finset.pair_comm _ _)⟩

/-- 線分の総数を N = n(n - 1)/2 とすると，2 本の選び方は N(N - 1)/2 = n(n - 1)(n + 1)(n - 2)/8 通り。 -/
theorem card_choices (hn : 3 ≤ n) (hV : IsRegularPolygon V) :
    ((choices V).card : ℝ) = n * (n - 1) * (n + 1) * (n - 2) / 8 := by
  rw [choices_eq hn hV, Finset.card_image_of_injOn (image_seg_injOn hn hV),
    Finset.card_powersetCard, card_chords, Nat.cast_choose_two, Nat.cast_choose_two]
  ring

/-- 選び方の総数は 0 でない。 -/
theorem card_choices_pos (hn : 3 ≤ n) (hV : IsRegularPolygon V) :
    (0 : ℝ) < (choices V).card := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [card_choices hn hV]
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have h2 : (0 : ℝ) < n - 2 := by linarith
  positivity

end Counting

/-! ### 主定理 -/

/-- (1) p₁ = 4/((n + 1)(n - 2))。 -/
theorem part1 {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane} (hV : IsRegularPolygon V) :
    p V 1 = 4 / ((n + 1) * (n - 2)) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  rw [p, card_filter_pieces hn hV, card_chosen_one hn hV, card_choices hn hV, Nat.cast_choose_two]
  field_simp
  norm_num

/-- (2) p₄ = (n - 3)/(3(n + 1))。 -/
theorem part2 {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane} (hV : IsRegularPolygon V) :
    p V 4 = (n - 3) / (3 * (n + 1)) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have hc : ((n.choose 4 : ℕ) : ℝ) = n * (n - 1) * (n - 2) * (n - 3) / 24 := by
    rw [Nat.cast_choose_eq_descPochhammer_div]
    simp [descPochhammer_succ_right, Nat.factorial]
  rw [p, card_filter_pieces hn hV, card_chosen_four hn hV, card_choices hn hV, hc]
  field_simp
  ring

/-- (3) k = 2 となる確率は p₂ = n(N - n)/_NC₂ = 4n(n - 3)/((n - 1)(n + 1)(n - 2))。 -/
theorem p_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane} (hV : IsRegularPolygon V) :
    p V 2 = 4 * n * (n - 3) / ((n - 1) * (n + 1) * (n - 2)) := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have hc : ((chords n \ edges n).card : ℝ) = n * (n - 1) / 2 - n := by
    have hsub : edges n ⊆ chords n := Finset.filter_subset _ _
    rw [Finset.cast_card_sdiff hsub, card_chords, card_edges hn,
      Nat.cast_choose_two]
  rw [p, card_filter_pieces hn hV, card_chosen_two hn hV, card_choices hn hV, Nat.cast_mul, hc]
  field_simp
  ring

/-- (3) p₃ = 1 - (p₁ + p₂ + p₄) なので，E_n = p₁ + 2p₂ + 3p₃ + 4p₄ = 3 - 2p₁ - p₂ + p₄。 -/
theorem expectation_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane}
    (hV : IsRegularPolygon V) : expectation V = 3 - 2 * p V 1 - p V 2 + p V 4 := by
  classical
  have hpos := card_choices_pos hn hV
  -- 断片の個数は 1，2，3，4 のどれか
  have hmem : ∀ s ∈ choices V, pieces V s ∈ ({1, 2, 3, 4} : Finset ℕ) := by
    intro s hs
    rw [choices_eq hn hV] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨ht, hc⟩ := Finset.mem_powersetCard.1 ht
    obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.1 hc
    rw [Finset.image_insert, Finset.image_singleton]
    rcases pieces_cases hn hV (ht (by simp)) (ht (by simp)) hef with h | h | h | h <;> simp [h]
  have hone : p V 1 + p V 2 + p V 3 + p V 4 = 1 := by
    have := Finset.card_eq_sum_card_fiberwise (f := pieces V) hmem
    simp only [p]
    rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hpos.ne']
    have h := congrArg (Nat.cast : ℕ → ℝ) this
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_add] at h
    linarith
  have hE : expectation V = p V 1 + 2 * p V 2 + 3 * p V 3 + 4 * p V 4 := by
    have h : ∑ s ∈ choices V, (pieces V s : ℝ) = ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ),
        (((choices V).filter fun s ↦ pieces V s = k).card : ℝ) * k := by
      rw [← Finset.sum_fiberwise_of_maps_to hmem]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.1 hs).2], Finset.sum_const,
        nsmul_eq_mul]
    simp only [expectation, p, h]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true]
    push_cast
    ring
  linarith

/-- (3) n → ∞ のとき E_n → 10/3：3 以上の各整数 n に対して正 n 角形 V n をとるとき，その期待値
E_n は 10/3 に収束する。 -/
theorem part3 {V : (n : ℕ) → Fin n → Plane}
    (hV : ∀ (n : ℕ) [NeZero n], 3 ≤ n → IsRegularPolygon (V n)) :
    Tendsto (fun n ↦ expectation (V n)) atTop (𝓝 (10 / 3)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  -- p₁ → 0，p₂ → 0，p₄ → 1/3（分母・分子を n の最高次の項で割る）
  have h1 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n + 1) * (n - 2))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ)⁻¹ ^ 2 / ((1 + (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹)))
        atTop (𝓝 (4 * 0 ^ 2 / ((1 + 0) * (1 - 2 * 0)))) :=
      ((hinv.pow 2).const_mul 4).div ((hinv.const_add 1).mul ((hinv.const_mul 2).const_sub 1))
        (by norm_num)
    rw [show (4 * 0 ^ 2 / ((1 + 0) * (1 - 2 * 0)) : ℝ) = 0 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) ≠ 0 := by linarith
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    have : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp
  have h2 : Tendsto (fun n : ℕ ↦ (4 : ℝ) * n * (n - 3) / ((n - 1) * (n + 1) * (n - 2))) atTop
      (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ)⁻¹ * (1 - 3 * (n : ℝ)⁻¹) /
        ((1 - (n : ℝ)⁻¹) * (1 + (n : ℝ)⁻¹) * (1 - 2 * (n : ℝ)⁻¹)))
        atTop (𝓝 (4 * 0 * (1 - 3 * 0) / ((1 - 0) * (1 + 0) * (1 - 2 * 0)))) :=
      ((hinv.const_mul 4).mul ((hinv.const_mul 3).const_sub 1)).div
        (((hinv.const_sub 1).mul (hinv.const_add 1)).mul ((hinv.const_mul 2).const_sub 1))
        (by norm_num)
    rw [show (4 * 0 * (1 - 3 * 0) / ((1 - 0) * (1 + 0) * (1 - 2 * 0)) : ℝ) = 0 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) ≠ 0 := by linarith
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    have : (n : ℝ) - 2 ≠ 0 := by linarith
    have : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp
  have h4 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 3) / (3 * (n + 1))) atTop (𝓝 (1 / 3)) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (-3 : ℝ) 3 1 (d := 3) (by norm_num) using 2
    ring
  have h := ((h1.const_mul 2).const_sub 3).sub h2 |>.add h4
  rw [show (3 - 2 * 0 - 0 + 1 / 3 : ℝ) = 10 / 3 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have : NeZero n := ⟨by omega⟩
  have hVn := hV n hn
  rw [expectation_eq hn hVn, part1 hn hVn, p_two hn hVn, part2 hn hVn]

namespace Alt.LinearityOfExpectation

/-- 断片の個数 = 1 +（選んだ対角線の本数）+（内部で交われば 1，交わらなければ 0）。
（4 つの場合のそれぞれで 1 = 1 + 0 + 0，2 = 1 + 1 + 0，3 = 1 + 2 + 0，4 = 1 + 2 + 1。） -/
theorem pieces_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane} (hV : IsRegularPolygon V)
    {t : Finset (Fin n × Fin n)} (ht : t ∈ (chords n).powersetCard 2) :
    pieces V (t.image (seg V)) =
      1 + ((chords n \ edges n) ∩ t).card + if pieces V (t.image (seg V)) = 4 then 1 else 0 := by
  classical
  obtain ⟨ht, hcard⟩ := Finset.mem_powersetCard.1 ht
  obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.1 hcard
  have he : e ∈ chords n := ht (by simp)
  have hf : f ∈ chords n := ht (by simp)
  rw [Finset.image_insert, Finset.image_singleton]
  have hcount : ((chords n \ edges n) ∩ {e, f}).card =
      (if e ∈ edges n then 0 else 1) + if f ∈ edges n then 0 else 1 := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
      Finset.sum_pair hef]
    simp only [Finset.mem_sdiff, he, hf, true_and, ite_not]
  rw [hcount]
  by_cases he' : e ∈ edges n <;> by_cases hf' : f ∈ edges n
  · simp [he', hf', pieces_of_edge_edge hn hV he' hf']
  · simp [he', hf', pieces_of_edge_diagonal hn hV he' hf hf']
  · rw [Finset.pair_comm]
    simp [he', hf', pieces_of_edge_diagonal hn hV hf' he he']
  · by_cases hc : Crosses e f
    · simp [he', hf', pieces_of_crosses hn hV he hf hc]
    · simp [he', hf', pieces_of_not_crosses hn hV he he' hf hf' hef hc]

/-- 対角線は n(n - 1)/2 - n = n(n - 3)/2 本。 -/
theorem card_diagonals {n : ℕ} (hn : 3 ≤ n) :
    ((chords n \ edges n).card : ℝ) = n * (n - 3) / 2 := by
  have hsub : edges n ⊆ chords n := Finset.filter_subset _ _
  rw [Finset.cast_card_sdiff hsub, card_chords, card_edges hn,
    Nat.cast_choose_two]
  ring

/-- 選んだ対角線の本数の総和：どの対角線も，もう 1 本の選び方が n(n - 1)/2 - 1 通りあるので，それだけの
選び方に現れる。 -/
theorem sum_card_diagonals (n : ℕ) :
    ∑ t ∈ (chords n).powersetCard 2, ((chords n \ edges n) ∩ t).card =
      (chords n \ edges n).card * (n.choose 2 - 1) := by
  refine Finset.sum_card_inter fun e he ↦ ?_
  have he' : {e} ⊆ chords n := Finset.singleton_subset_iff.2 (Finset.mem_sdiff.1 he).1
  have h := Finset.card_filter_powersetCard_subset {e} (chords n) 2 he' (by simp)
  simpa [card_chords] using h

/-- 期待値の線形性より，E_n = 1 +（対角線の本数の期待値）+ p₄ = 1 + 2(n - 3)/(n - 1) + p₄。 -/
theorem expectation_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) {V : Fin n → Plane}
    (hV : IsRegularPolygon V) : expectation V = 1 + 2 * (n - 3) / (n - 1) + p V 4 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hpos := (card_choices_pos hn hV).ne'
  have hchoices : (choices V).card = ((chords n).powersetCard 2).card := by
    rw [choices_eq hn hV, Finset.card_image_of_injOn (image_seg_injOn hn hV)]
  -- 断片の個数の総和 =（選び方の総数）+（選んだ対角線の本数の総和）+（内部で交わる選び方の数）
  have hsum : ∑ s ∈ choices V, pieces V s = (choices V).card +
      (chords n \ edges n).card * (n.choose 2 - 1) + (chosen V 4).card := by
    rw [hchoices, choices_eq hn hV, Finset.sum_image (image_seg_injOn hn hV),
      Finset.sum_congr rfl fun t ht ↦ pieces_eq hn hV ht, Finset.sum_add_distrib,
      Finset.sum_add_distrib, sum_card_diagonals, ← Finset.card_eq_sum_ones, chosen,
      Finset.card_filter]
  have hN : 1 ≤ n.choose 2 := Nat.choose_pos (by omega)
  rw [expectation, ← Nat.cast_sum, hsum, p, card_filter_pieces hn hV]
  push_cast [hN]
  rw [add_div, add_div, div_self hpos, card_diagonals hn, card_choices hn hV,
    Nat.cast_choose_two]
  congr 2
  field_simp
  ring

/-- (3) 別解（期待値の線形性）：n → ∞ のとき E_n = 1 + 2(n - 3)/(n - 1) + (n - 3)/(3(n + 1))
→ 1 + 2 + 1/3 = 10/3：3 以上の各整数 n に対して正 n 角形 V n をとるとき，その期待値
E_n は 10/3 に収束する。 -/
theorem part3 {V : (n : ℕ) → Fin n → Plane}
    (hV : ∀ (n : ℕ) [NeZero n], 3 ≤ n → IsRegularPolygon (V n)) :
    Tendsto (fun n ↦ expectation (V n)) atTop (𝓝 (10 / 3)) := by
  have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) - 3) / (n - 1)) atTop (𝓝 2) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (-6 : ℝ) (-1) 2 (d := 1) one_ne_zero using 2
    · ring
    · norm_num
  have h4 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 3) / (3 * (n + 1))) atTop (𝓝 (1 / 3)) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds (-3 : ℝ) 3 1 (d := 3) (by norm_num) using 2
    ring
  have h := (h2.const_add 1).add h4
  rw [show (1 + 2 + 1 / 3 : ℝ) = 10 / 3 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have : NeZero n := ⟨by omega⟩
  rw [expectation_eq hn (hV n hn), part2 hn (hV n hn)]

end Alt.LinearityOfExpectation

end NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem02
