module

public import Mathlib

/-!
# 2曲線で挟まれた領域（囲まれた部分の特定）

受験数学で公式として使われるが Mathlib に（その形では）ないもの。「曲線 C と直線 ℓ で囲まれた
部分」を，C と ℓ の和集合 S の補集合の連結成分のうち有界なもの（の和集合）として書いたとき，
それが連続な2曲線 y = u(x)，y = v(x) で挟まれた a < x < b の部分（Mathlib の `regionBetween`）に
一致することを示すための定理。

- 2曲線で挟まれた部分は連結かつ有界。境界を含めた縦線集合は有界閉集合（コンパクト）。
- S 上にない点の集合 F に含まれ，F の中を通って外へ出られない連結な開集合は，F の連結成分
  （囲まれた部分を，それをなす不等式などで書いた集合と見なしてよいこと）。
- S と交わらず，境界のうち S 上にない点を含まない2曲線で挟まれた部分は，Sᶜ の連結成分。
- S と交わらずにいくらでも遠くへ行く道（半直線）が出る点を含む Sᶜ の連結成分は有界でない。
- 以上をまとめて，囲まれた部分 = 2曲線で挟まれた部分。
- 2点で交わる（または接する）2つのグラフ y = u(x)，y = v(x) で囲まれた部分（放物線と直線で囲まれた
  部分など）は，2つのグラフの間の縦線集合。
- 2つの弧 y = u(x)，y = v(x)（a ≤ x ≤ b）と両端の縦の線分 x = a，x = b からなる閉曲線で囲まれた
  部分は，2つの弧の間の縦線集合（端点で2つの弧がつながるときは，線分が1点に縮む）。
- 2曲線が区間の内側でも交わる（接する）とき，囲まれた部分は，上下を決めずに y が2曲線の間にある
  縦線集合（`Set.uIcc`）。部分ごとに扱うときは，内側の交点で区間を分けた縦線集合のそれぞれ。

平面 `EuclideanSpace ℝ (Fin 2)` で書いた囲まれた部分を `ℝ × ℝ` の定理で扱うために，囲まれた部分が
連続な線形同型で移ること（座標平面の囲まれた部分を `ℝ × ℝ` で考えてよいこと）も置く。

囲まれた部分は境界を含めて（閉包 `closure` で）書くので，それが a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形に
一致することも置く。

3直線で囲まれた三角形についても，同じ言葉で書いた定理を置く。

- どの2本も交わる3直線で囲まれた部分は，3交点を頂点とする三角形の内部（3本が1点で交わるときは空）。
- その面積は，3交点の凸包の面積。
-/

@[expose] public section

namespace NyushiMath

/-- a < x < b で連続な2曲線 y = u(x)，y = v(x)（a < x < b で u < v）で挟まれた a < x < b の部分は
連結。 -/
theorem isPreconnected_regionBetween_of_continuousOn {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Ioo a b)) (hv : ContinuousOn v (Set.Ioo a b))
    (huv : ∀ x ∈ Set.Ioo a b, u x < v x) :
    IsPreconnected (regionBetween u v (Set.Ioo a b)) := by
  have : regionBetween u v (Set.Ioo a b) =
      (fun q : ℝ × ℝ ↦ (q.1, u q.1 + q.2 * (v q.1 - u q.1))) '' (Set.Ioo a b ×ˢ Set.Ioo 0 1) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, h₁, h₂⟩
      have hd : 0 < v x - u x := by linarith
      refine ⟨(x, (y - u x) / (v x - u x)), ⟨hx, div_pos (by linarith) hd, ?_⟩, ?_⟩
      · rw [div_lt_one hd]
        linarith
      · simp only [Prod.mk.injEq, true_and]
        rw [div_mul_cancel₀ _ hd.ne']
        ring
    · rintro ⟨⟨x', t⟩, ⟨hx, ht₀, ht₁⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hd := huv x' hx
      refine ⟨hx, ?_, ?_⟩
      · nlinarith
      · nlinarith
  rw [this]
  have hmaps : Set.MapsTo Prod.fst (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1) (Set.Ioo a b) :=
    fun _ hq ↦ hq.1
  have hu' := hu.comp continuousOn_fst hmaps
  have hv' := hv.comp continuousOn_fst hmaps
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (continuousOn_fst.prodMk (hu'.add (continuousOn_snd.mul (hv'.sub hu'))))

/-- 連続な2曲線 y = u(x)，y = v(x)（a < x < b で u < v）で挟まれた a < x < b の部分は連結。
`isPreconnected_regionBetween_of_continuousOn` で u，v が実数全体で連続な場合。 -/
theorem isPreconnected_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x) :
    IsPreconnected (regionBetween u v (Set.Ioo a b)) :=
  isPreconnected_regionBetween_of_continuousOn hu.continuousOn hv.continuousOn huv

/-- a ≤ x ≤ b で連続な2曲線で挟まれた a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の部分は有界。 -/
theorem isBounded_between_of_continuousOn {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    Bornology.IsBounded
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hu
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hv
  refine ((Metric.isBounded_Icc a b).prod (Metric.isBounded_Icc (-C₁) C₂)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩
  have e₁ := hC₁ x hx
  have e₂ := hC₂ x hx
  rw [Real.norm_eq_abs, abs_le] at e₁ e₂
  exact Set.mk_mem_prod hx ⟨by linarith, by linarith⟩

/-- 連続な2曲線で挟まれた a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の部分は有界。
`isBounded_between_of_continuousOn` で u，v が実数全体で連続な場合。 -/
theorem isBounded_between {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (a b : ℝ) :
    Bornology.IsBounded
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} :=
  isBounded_between_of_continuousOn hu.continuousOn hv.continuousOn

/-- a ≤ x ≤ b で連続な2曲線で挟まれた a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の部分は閉集合。 -/
theorem isClosed_between {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b)) :
    IsClosed {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  have hs : IsClosed (Prod.fst ⁻¹' Set.Icc a b : Set (ℝ × ℝ)) :=
    isClosed_Icc.preimage continuous_fst
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - u p.1, v p.1 - p.2))
      (Prod.fst ⁻¹' Set.Icc a b) :=
    (continuous_snd.continuousOn.sub (hu.comp continuous_fst.continuousOn fun _ hp ↦ hp)).prodMk
      ((hv.comp continuous_fst.continuousOn fun _ hp ↦ hp).sub continuous_snd.continuousOn)
  convert hf.preimage_isClosed_of_isClosed hs (isClosed_Ici.prod isClosed_Ici :
    IsClosed (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))) using 1
  ext p
  simp [sub_nonneg]

/-- a ≤ x ≤ b で連続な2曲線で挟まれた a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の部分は有界閉集合
（コンパクト）。 -/
theorem isCompact_between {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b)) :
    IsCompact {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_between hu hv)
    (isBounded_between_of_continuousOn hu hv)

/-- 連続な2曲線で挟まれた a < x < b の部分（境界を含まない）は有界。`isBounded_between` の部分集合。 -/
theorem isBounded_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (a b : ℝ) :
    Bornology.IsBounded (regionBetween u v (Set.Ioo a b)) :=
  (isBounded_between hu hv a b).subset fun _ hp ↦
    ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩

/-- 囲まれた部分の外へは出られない：F（S 上にない点の集合）の点 p を含む連結成分は，p を含む開集合
U に含まれる。ただし，U を含む閉集合 K について F ∩ K ⊆ U とする（F の中を通って U の外へ出られない）。 -/
theorem connectedComponentIn_subset_of_isOpen {α : Type*} [TopologicalSpace α] {F U K : Set α}
    (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K) (hFK : F ∩ K ⊆ U) {p : α} (hp : p ∈ U) :
    connectedComponentIn F p ⊆ U := by
  by_cases hpF : p ∈ F
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hK.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 hUK)
      (fun q hq ↦ by
        by_cases hqK : q ∈ K
        · exact Or.inl (hFK ⟨connectedComponentIn_subset _ _ hq, hqK⟩)
        · exact Or.inr hqK)
      ⟨p, mem_connectedComponentIn hpF, hp⟩
  · rw [connectedComponentIn_eq_empty hpF]
    exact Set.empty_subset _

/-- 囲まれた部分は，その部分をなす連結な開集合に一致する：F（S 上にない点の集合）の点 p を含む
連結成分は，p を含む連結な開集合 U に一致する。ただし U ⊆ F で，U を含む閉集合 K について
F ∩ K ⊆ U とする（F の中を通って U の外へ出られない）。 -/
theorem connectedComponentIn_eq_of_isOpen {α : Type*} [TopologicalSpace α] {F U K : Set α}
    (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K) (hUF : U ⊆ F) (hFK : F ∩ K ⊆ U)
    (hc : IsPreconnected U) {p : α} (hp : p ∈ U) : connectedComponentIn F p = U :=
  Set.Subset.antisymm (connectedComponentIn_subset_of_isOpen hU hK hUK hFK hp)
    (hc.subset_connectedComponentIn hp hUF)

/-- S 上の点を除いた集合で p を含む連結成分は，p を含む領域 R（連続な2曲線 y = u(x)，y = v(x) で
挟まれた a < x < b の部分）に一致する。ただし R は S と交わらず，R に境界を加えた部分のうち R に
入らない点はすべて S 上にあるとする。`connectedComponentIn_eq_of_isOpen` で U が2曲線で挟まれた
部分の場合。 -/
theorem connectedComponentIn_eq_regionBetween {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    {p : ℝ × ℝ} (hp : p ∈ regionBetween u v (Set.Ioo a b)) :
    connectedComponentIn Sᶜ p = regionBetween u v (Set.Ioo a b) := by
  have hRo : IsOpen (regionBetween u v (Set.Ioo a b)) :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt (hu.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (hv.comp continuous_fst)))
  exact connectedComponentIn_eq_of_isOpen hRo
    (isClosed_between hu.continuousOn hv.continuousOn)
    (fun q hq ↦ ⟨Set.Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩) hRS
    (fun q ⟨hqS, hqK⟩ ↦ hKS q hqK.1 hqK.2 hqS) (isPreconnected_regionBetween hu hv huv) hp

/-- p から出る連続な道 φ(t)（t ≥ 0）が S と交わらず，いくらでも遠くへ行くならば，S 上の点を除いた
集合で p を含む連結成分は有界でない。 -/
theorem not_isBounded_connectedComponentIn_of_path {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (φ : ℝ → ℝ × ℝ) (hφ : Continuous φ) (h0 : φ 0 = p) (hS : ∀ t, 0 ≤ t → φ t ∈ Sᶜ)
    (hunb : ∀ C, ∃ t, 0 ≤ t ∧ (C < |(φ t).1| ∨ C < |(φ t).2|)) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  intro hb
  have hsub : φ '' Set.Ici 0 ⊆ connectedComponentIn Sᶜ p := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_Ici.image _ hφ.continuousOn
    · exact ⟨0, Set.mem_Ici.2 le_rfl, h0⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hS t ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  obtain ⟨t, ht, hCt⟩ := hunb C
  have h := hC _ ⟨t, ht, rfl⟩
  have h₁ := norm_fst_le (φ t)
  have h₂ := norm_snd_le (φ t)
  rw [Real.norm_eq_abs] at h₁ h₂
  rcases hCt with hCt | hCt <;> linarith

/-- S 上にない点 p から伸びる半直線 {p + tv | t ≥ 0}（v ≠ 0）が S と交わらなければ，S 上の点を
除いた集合で p を含む連結成分は有界でない（半直線を通っていくらでも遠くへ行ける）。ノルム空間の点で
書いた一般形。 -/
theorem not_isBounded_connectedComponentIn_of_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} {p v : E} (hv : v ≠ 0) (h : ∀ t : ℝ, 0 ≤ t → p + t • v ∉ S) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  intro hb
  have hsub : (fun t : ℝ ↦ p + t • v) '' Set.Ici 0 ⊆ connectedComponentIn Sᶜ p := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_Ici.image _ (by fun_prop)
    · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  -- t = (|C| + ‖p‖ + 1) / ‖v‖ の点はノルムが C より大きい
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have ht : 0 ≤ (|C| + ‖p‖ + 1) / ‖v‖ := by positivity
  have h₁ := hC _ ⟨_, ht, rfl⟩
  have h₂ : ‖((|C| + ‖p‖ + 1) / ‖v‖) • v‖ = |C| + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, div_mul_cancel₀ _ hv'.ne']
  have h₃ := norm_sub_le (p + ((|C| + ‖p‖ + 1) / ‖v‖) • v) p
  rw [add_sub_cancel_left, h₂] at h₃
  linarith [le_abs_self C]

/-- S 上にない点 p から伸びる半直線 {p + tv | t ≥ 0}（v ≠ 0）が S と交わらなければ，S 上の点を
除いた集合で p を含む連結成分は有界でない（`not_isBounded_connectedComponentIn_of_add_smul` で
座標平面 `ℝ × ℝ` の場合。半直線の点を成分で書く）。 -/
theorem not_isBounded_connectedComponentIn_of_ray {S : Set (ℝ × ℝ)} {p v : ℝ × ℝ} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → (p.1 + t * v.1, p.2 + t * v.2) ∉ S) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) :=
  not_isBounded_connectedComponentIn_of_add_smul hv fun t ht ↦ by
    convert h t ht using 1

/-- S 上の点のうち p と x 座標が等しいものがすべて p より下にあれば，S 上の点を除いた集合で p を
含む連結成分は有界でない（`not_isBounded_connectedComponentIn_of_ray` で上向きの半直線の場合）。 -/
theorem not_isBounded_connectedComponentIn_of_above {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : ∀ q ∈ S, q.1 = p.1 → q.2 < p.2) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  refine not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp) fun t ht hq ↦ ?_
  have := h _ hq (by simp)
  simp only [mul_one] at this
  linarith

/-- S 上の点のうち p と x 座標が等しいものがすべて p より上にあれば，S 上の点を除いた集合で p を
含む連結成分は有界でない（`not_isBounded_connectedComponentIn_of_ray` で下向きの半直線の場合）。 -/
theorem not_isBounded_connectedComponentIn_of_below {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : ∀ q ∈ S, q.1 = p.1 → p.2 < q.2) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  refine not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp) fun t ht hq ↦ ?_
  have := h _ hq (by simp)
  simp only [mul_neg, mul_one] at this
  linarith

/-- S 上の点のうち p と y 座標が等しいものがすべて p より左にあれば，S 上の点を除いた集合で p を
含む連結成分は有界でない（`not_isBounded_connectedComponentIn_of_ray` で右向きの半直線の場合）。 -/
theorem not_isBounded_connectedComponentIn_of_right {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : ∀ q ∈ S, q.2 = p.2 → q.1 < p.1) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  refine not_isBounded_connectedComponentIn_of_ray (v := (1, 0)) (by simp) fun t ht hq ↦ ?_
  have := h _ hq (by simp)
  simp only [mul_one] at this
  linarith

/-- S 上の点のうち p と y 座標が等しいものがすべて p より右にあれば，S 上の点を除いた集合で p を
含む連結成分は有界でない（`not_isBounded_connectedComponentIn_of_ray` で左向きの半直線の場合）。 -/
theorem not_isBounded_connectedComponentIn_of_left {S : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : ∀ q ∈ S, q.2 = p.2 → p.1 < q.1) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  refine not_isBounded_connectedComponentIn_of_ray (v := (-1, 0)) (by simp) fun t ht hq ↦ ?_
  have := h _ hq (by simp)
  simp only [mul_neg, mul_one] at this
  linarith

/-- 区間 a ≤ x ≤ b の外では S が1つのグラフ y = w(x) の上にしかないとき，x 座標がその区間の外に
ある S 上にない点 p を含む Sᶜ の連結成分は有界でない（p の縦線上にある S の点は (p.1, w(p.1)) だけ
なので，p がそれより下なら下へ，そうでなければ上へ遠くへ行ける）。w の連続性は要らない。 -/
theorem not_isBounded_connectedComponentIn_of_notMem_Icc {S : Set (ℝ × ℝ)} {w : ℝ → ℝ}
    {a b : ℝ} (hS : ∀ q ∈ S, q.1 ∉ Set.Icc a b → q.2 = w q.1) {p : ℝ × ℝ} (hp : p ∉ S)
    (hx : p.1 ∉ Set.Icc a b) : ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  have hq : ∀ q ∈ S, q.1 = p.1 → q.2 = w p.1 := fun q hq h ↦ by
    rw [← h]
    exact hS q hq (by rw [h]; exact hx)
  rcases lt_or_ge p.2 (w p.1) with h | h
  · exact not_isBounded_connectedComponentIn_of_below fun q hq' h' ↦ (hq q hq' h') ▸ h
  · refine not_isBounded_connectedComponentIn_of_above fun q hq' h' ↦ ?_
    rcases h.lt_or_eq with h | h
    · exact (hq q hq' h') ▸ h
    · -- p.2 = w(p.1) なら，縦線上の S の点は p 自身になってしまう
      have hqp : q = p := Prod.ext h' ((hq q hq' h').trans h)
      exact absurd (hqp ▸ hq') hp

/-- 2つのグラフ y = u(x)，y = v(x)（u，v は連続）の上にある S について，どちらのグラフ上にもない点
(x, y) から，x 座標が x + td（t ≥ 0，d ≠ 0）の範囲で2つのグラフが交わらなければ，S 上の点を除いた
集合で (x, y) を含む連結成分は有界でない（2つのグラフとの上下関係を保ったまま，道
(x + td, u(x + td) + s(v(x + td) - u(x + td)))（s は t = 0 で (x, y) を通る定数）で遠くへ行ける）。 -/
theorem not_isBounded_connectedComponentIn_of_graphs {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hS : ∀ q ∈ S, q.2 = u q.1 ∨ q.2 = v q.1)
    {x y d : ℝ} (hd : d ≠ 0) (hne : ∀ t, 0 ≤ t → u (x + t * d) ≠ v (x + t * d))
    (hyu : y ≠ u x) (hyv : y ≠ v x) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ (x, y)) := by
  have h₀ : v x - u x ≠ 0 := sub_ne_zero.2 (by simpa using (hne 0 le_rfl).symm)
  set s := (y - u x) / (v x - u x) with hs
  have hs₀ : s ≠ 0 := div_ne_zero (sub_ne_zero.2 hyu) h₀
  have hs₁ : s ≠ 1 := fun h ↦ hyv (by rw [hs, div_eq_one_iff_eq h₀] at h; linarith)
  refine not_isBounded_connectedComponentIn_of_path
    (fun t ↦ (x + t * d, u (x + t * d) + s * (v (x + t * d) - u (x + t * d)))) (by fun_prop)
    ?_ (fun t ht hq ↦ ?_) (fun C ↦ ?_)
  · simp only [zero_mul, add_zero, hs, div_mul_cancel₀ _ h₀, add_sub_cancel]
  · have hne' := sub_ne_zero.2 (hne t ht).symm
    rcases hS _ hq with h | h <;> dsimp only at h
    · exact mul_ne_zero hs₀ hne' (by linarith)
    · exact mul_ne_zero (sub_ne_zero.2 hs₁) hne' (by linarith)
  · -- t = (|C| + |x| + 1)/|d| とすれば |x + td| ≥ |td| - |x| = |C| + 1 > C
    have hd' := abs_pos.2 hd
    refine ⟨(|C| + |x| + 1) / |d|, by positivity, Or.inl ?_⟩
    have h₁ : |(|C| + |x| + 1) / |d| * d| = |C| + |x| + 1 := by
      rw [abs_mul, abs_div, abs_abs, abs_of_pos (by positivity : 0 < |C| + |x| + 1),
        div_mul_cancel₀ _ hd'.ne']
    have h₂ := abs_sub (x + (|C| + |x| + 1) / |d| * d) x
    rw [add_sub_cancel_left, h₁] at h₂
    dsimp only
    linarith [le_abs_self C]

/-- 2曲線で挟まれた領域（囲まれた部分の特定）：S 上にない点のうち，S を横切らずに行ける範囲
（Sᶜ の連結成分）が有界であるもの全体は，連続な2曲線 y = u(x)，y = v(x)（a < x < b で u < v）で
挟まれた a < x < b の部分 R に一致する。ただし R は S と交わらず，R に境界を加えた部分のうち R に
入らない点はすべて S 上にあり，R の外の S 上にない点を含む連結成分は有界でないとする。 -/
theorem enclosed_eq_regionBetween {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    (hout : ∀ p, p ∉ S → p ∉ regionBetween u v (Set.Ioo a b) →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      regionBetween u v (Set.Ioo a b) := by
  ext p
  constructor
  · rintro ⟨hpS, hb⟩
    by_contra hR
    exact hout p hpS hR hb
  · intro hp
    refine ⟨hRS hp, ?_⟩
    rw [connectedComponentIn_eq_regionBetween hu hv huv hRS hKS hp]
    exact isBounded_regionBetween hu hv a b

/-! ### 境界を含めた囲まれた部分 -/

/-- 2曲線で挟まれた部分に境界を含めたもの：a < b で，連続な2曲線 y = u(x)，y = v(x)（a < x < b で
u < v）で挟まれた a < x < b の部分の閉包は，a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形。 -/
theorem closure_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {a b : ℝ}
    (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x) :
    closure (regionBetween u v (Set.Ioo a b)) =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  apply Set.Subset.antisymm
  · exact closure_minimal
      (fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩)
      (isClosed_between hu.continuousOn hv.continuousOn)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    -- y = (1 - t)u(x) + tv(x)（0 ≤ t ≤ 1）と表し，(x, t) を a < x < b，0 < t < 1 の点で近づける
    dsimp only at hx hy
    rw [← segment_eq_Icc (hy.1.trans hy.2), segment_eq_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hφ : Continuous fun q : ℝ × ℝ ↦ (q.1, (1 - q.2) • u q.1 + q.2 • v q.1) := by fun_prop
    have hxt : (x, t) ∈ closure (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1) := by
      rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo zero_ne_one]
      exact ⟨hx, ht⟩
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ (q.1, (1 - q.2) • u q.1 + q.2 • v q.1))
        (Set.Ioo a b ×ˢ Set.Ioo 0 1) (regionBetween u v (Set.Ioo a b)) := by
      rintro ⟨x, t⟩ ⟨hx, ht₀, ht₁⟩
      have h := huv x hx
      dsimp only at ht₀ ht₁
      refine ⟨hx, ?_, ?_⟩ <;> simp only [smul_eq_mul] <;> nlinarith
    have h := map_mem_closure hφ hxt hmaps
    exact h

/-- 2曲線で囲まれた図形（境界を含む）：S で囲まれた部分（S 上にない点のうち，S を横切らずに行ける
範囲（Sᶜ の連結成分）が有界であるもの全体）に境界を含めたものは，a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す
図形に一致する。仮定は，a < b のほかは `enclosed_eq_regionBetween` と同じ。 -/
theorem closure_enclosed_eq_between {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (hab : a < b)
    (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    (hout : ∀ p, p ∉ S → p ∉ regionBetween u v (Set.Ioo a b) →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  rw [enclosed_eq_regionBetween hu hv huv hRS hKS hout, closure_regionBetween hu hv hab huv]

/-! ### 2つのグラフで囲まれた部分 -/

/-- 2つのグラフと縦の線分で囲まれた図形（境界を含む）：S が2つのグラフ y = u(x)，y = v(x)（u，v は
連続）と縦の線分 x = a，x = b（u(x) ≤ y ≤ v(x)）の上にあり，a ≤ x ≤ b の部分の2つの弧と2つの線分を
含み，a < x < b で u(x) < v(x)，u(a) ≤ v(a)，u(b) ≤ v(b) のとき，S で囲まれた部分（境界を含む）は
a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形に一致する。ただし，x < a または x > b にある S 上にない点を
含む Sᶜ の連結成分は有界でないとする。`closure_enclosed_eq_between` の仮定のうち，a ≤ x ≤ b の点に
ついてのものを示したもの。 -/
theorem closure_enclosed_eq_between_of_graphs_segments {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (hab : a < b)
    (huv : ∀ x ∈ Set.Ioo a b, u x < v x) (ha : u a ≤ v a) (hb : u b ≤ v b)
    (hS : ∀ q ∈ S, q.2 = u q.1 ∨ q.2 = v q.1 ∨
      ((q.1 = a ∨ q.1 = b) ∧ q.2 ∈ Set.Icc (u q.1) (v q.1)))
    (hSu : ∀ x ∈ Set.Icc a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Icc a b, (x, v x) ∈ S)
    (hSab : ∀ q : ℝ × ℝ, (q.1 = a ∨ q.1 = b) → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ S)
    (hout : ∀ p, p ∉ S → p.1 ∉ Set.Icc a b →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  -- a ≤ x ≤ b では u(x) ≤ v(x)
  have hle {x : ℝ} (hx : x ∈ Set.Icc a b) : u x ≤ v x := by
    rcases eq_or_lt_of_le hx.1 with rfl | h₁
    · exact ha
    rcases eq_or_lt_of_le hx.2 with rfl | h₂
    · exact hb
    exact (huv x ⟨h₁, h₂⟩).le
  -- S 上の点 (x, y) で a ≤ x ≤ b のものは u(x) ≤ y ≤ v(x)
  have hSK {q : ℝ × ℝ} (hq : q ∈ S) (hx : q.1 ∈ Set.Icc a b) :
      q.2 ∈ Set.Icc (u q.1) (v q.1) := by
    rcases hS q hq with h | h | ⟨-, h⟩
    · rw [h]
      exact ⟨le_rfl, hle hx⟩
    · rw [h]
      exact ⟨hle hx, le_rfl⟩
    · exact h
  -- a ≤ x ≤ b で S 上にない点 (x, y) が u(x) ≤ y ≤ v(x) ならば，a < x < b，u(x) < y < v(x)
  have hR {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc (u x) (v x)) (hq : (x, y) ∉ S) :
      (x, y) ∈ regionBetween u v (Set.Ioo a b) := by
    refine ⟨⟨lt_of_le_of_ne hx.1 fun h ↦ hq (hSab _ (Or.inl h.symm) hy),
      lt_of_le_of_ne hx.2 fun h ↦ hq (hSab _ (Or.inr h) hy)⟩, lt_of_le_of_ne hy.1 ?_,
      lt_of_le_of_ne hy.2 ?_⟩
    · intro h
      exact hq ((show (x, y) = (x, u x) from Prod.ext rfl h.symm) ▸ hSu x hx)
    · intro h
      exact hq ((show (x, y) = (x, v x) from Prod.ext rfl h) ▸ hSv x hx)
  refine closure_enclosed_eq_between hu hv hab huv ?_ (fun q hx hy hq ↦ hR hx hy hq) ?_
  · -- 2つのグラフで挟まれた a < x < b の部分は S と交わらない
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ hq
    rcases hS _ hq with h | h | ⟨h | h, -⟩
    · exact h₁.ne' h
    · exact h₂.ne h
    · exact hx.1.ne' h
    · exact hx.2.ne h
  · -- 囲まれた部分の外の点：a ≤ x ≤ b でグラフより上なら上へ，下なら下へ，x < a，x > b なら仮定から
    rintro ⟨x, y⟩ hq hnR
    by_cases hx : x ∈ Set.Icc a b
    · rcases lt_or_ge (v x) y with hy | hy
      · refine not_isBounded_connectedComponentIn_of_above fun q hq' hqx ↦ ?_
        dsimp only at hqx ⊢
        have := (hSK hq' (hqx ▸ hx)).2
        rw [hqx] at this
        exact this.trans_lt hy
      rcases lt_or_ge y (u x) with hy' | hy'
      · refine not_isBounded_connectedComponentIn_of_below fun q hq' hqx ↦ ?_
        dsimp only at hqx ⊢
        have := (hSK hq' (hqx ▸ hx)).1
        rw [hqx] at this
        exact hy'.trans_le this
      exact absurd (hR hx ⟨hy', hy⟩ hq) hnR
    · exact hout _ hq hx

/-- 2つのグラフで囲まれた図形（境界を含む）：S が2つのグラフ y = u(x)，y = v(x)（u，v は連続）の
上にあり，a ≤ x ≤ b の部分の2つの弧を含み，a < x < b で u(x) < v(x)，x = a，b で u(x) = v(x) のとき，
S で囲まれた部分（境界を含む）は a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形に一致する。ただし，
x < a または x > b にある S 上にない点を含む Sᶜ の連結成分は有界でないとする。
`closure_enclosed_eq_between_of_graphs_segments` で両端の線分が1点に縮む場合。 -/
theorem closure_enclosed_eq_between_of_graphs {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (hab : a < b)
    (huv : ∀ x ∈ Set.Ioo a b, u x < v x) (ha : u a = v a) (hb : u b = v b)
    (hS : ∀ q ∈ S, q.2 = u q.1 ∨ q.2 = v q.1)
    (hSu : ∀ x ∈ Set.Icc a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Icc a b, (x, v x) ∈ S)
    (hout : ∀ p, p ∉ S → p.1 ∉ Set.Icc a b →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  refine closure_enclosed_eq_between_of_graphs_segments hu hv hab huv ha.le hb.le
    (fun q hq ↦ (hS q hq).imp_right Or.inl) hSu hSv (fun ⟨x, y⟩ hx hy ↦ ?_) hout
  -- x = a，b では u(x) = v(x) だから，線分は1点 (x, u(x))
  dsimp only at hx hy
  rcases hx with rfl | rfl
  · obtain rfl : y = u x := le_antisymm (ha ▸ hy.2) hy.1
    exact hSu x ⟨le_rfl, hab.le⟩
  · obtain rfl : y = u x := le_antisymm (hb ▸ hy.2) hy.1
    exact hSu x ⟨hab.le, le_rfl⟩

/-- 2つのグラフ y = u(x)，y = v(x)（u，v は連続）の和集合 S について，x < a，x > b で u(x) ≠ v(x)
ならば，x < a または x > b にある S 上にない点 p を含む Sᶜ の連結成分は有界でない（x < a なら左へ，
x > b なら右へ，2つのグラフの間を通って遠くへ行ける）。 -/
theorem not_isBounded_connectedComponentIn_graph_union_graph {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hS : ∀ q, q ∈ S ↔ q.2 = u q.1 ∨ q.2 = v q.1)
    {a b : ℝ} (hne : ∀ x, x ∉ Set.Icc a b → u x ≠ v x) {p : ℝ × ℝ} (hp : p ∉ S)
    (hx : p.1 ∉ Set.Icc a b) : ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  obtain ⟨x, y⟩ := p
  have hyu : y ≠ u x := fun h ↦ hp ((hS _).2 (Or.inl h))
  have hyv : y ≠ v x := fun h ↦ hp ((hS _).2 (Or.inr h))
  rcases not_and_or.1 hx with hx | hx <;> push Not at hx
  · refine not_isBounded_connectedComponentIn_of_graphs hu hv (fun q hq ↦ (hS q).1 hq)
      (d := -1) (by norm_num) (fun t ht ↦ hne _ fun h ↦ ?_) hyu hyv
    linarith [h.1]
  · refine not_isBounded_connectedComponentIn_of_graphs hu hv (fun q hq ↦ (hS q).1 hq)
      (d := 1) (by norm_num) (fun t ht ↦ hne _ fun h ↦ ?_) hyu hyv
    linarith [h.2]

/-- 2つのグラフで囲まれた部分：u，v が連続で，a < x < b で u(x) < v(x)，x = a，b で u(x) = v(x)，
x < a，x > b で u(x) ≠ v(x) のとき，2つのグラフ y = u(x)，y = v(x) の和集合 S で囲まれた部分（境界を
含む）は a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形。2点で交わる（または接する）2曲線で囲まれた部分の
面積を出すときに答案で暗黙に使う。 -/
theorem closure_enclosed_graph_union_graph {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hS : ∀ q, q ∈ S ↔ q.2 = u q.1 ∨ q.2 = v q.1)
    {a b : ℝ} (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x) (ha : u a = v a)
    (hb : u b = v b) (hne : ∀ x, x ∉ Set.Icc a b → u x ≠ v x) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} :=
  closure_enclosed_eq_between_of_graphs hu hv hab huv ha hb (fun q hq ↦ (hS q).1 hq)
    (fun _ _ ↦ (hS _).2 (Or.inl rfl)) (fun _ _ ↦ (hS _).2 (Or.inr rfl))
    fun _ hq hx ↦ not_isBounded_connectedComponentIn_graph_union_graph hu hv hS hne hq hx

/-- 放物線と直線で囲まれた部分：u，v が連続で，v(x) - u(x) = k(x - a)(b - x)（k > 0，a < b）のとき，
2つのグラフ y = u(x)，y = v(x) の和集合 S で囲まれた部分（境界を含む）は a ≤ x ≤ b，
u(x) ≤ y ≤ v(x) の表す図形。`closure_enclosed_graph_union_graph` で v - u が2次式の場合。 -/
theorem closure_enclosed_graph_union_graph_of_quadratic {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hS : ∀ q, q ∈ S ↔ q.2 = u q.1 ∨ q.2 = v q.1)
    {k a b : ℝ} (hk : 0 < k) (hab : a < b) (h : ∀ x, v x - u x = k * (x - a) * (b - x)) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  refine closure_enclosed_graph_union_graph hu hv hS hab (fun x hx ↦ ?_) ?_ ?_ fun x hx ↦ ?_
  · have := mul_pos (mul_pos hk (sub_pos.2 hx.1)) (sub_pos.2 hx.2)
    linarith [h x]
  · linarith [h a, show k * (a - a) * (b - a) = 0 by ring]
  · linarith [h b, show k * (b - a) * (b - b) = 0 by ring]
  · -- x < a または x > b では (x - a)(b - x) < 0
    have : (x - a) * (b - x) < 0 := by
      rcases not_and_or.1 hx with hx | hx <;> push Not at hx
      · exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      · exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have := mul_neg_of_pos_of_neg hk this
    intro he
    linarith [h x, mul_assoc k (x - a) (b - x)]

/-- 2つのグラフと両端の縦の線分で囲まれた部分：u，v が連続で，a < b，a < x < b で u(x) < v(x)，
u(a) ≤ v(a)，u(b) ≤ v(b) のとき，2つの弧 y = u(x)，y = v(x)（a ≤ x ≤ b）と縦の線分 x = a
（u(a) ≤ y ≤ v(a)），x = b（u(b) ≤ y ≤ v(b)）からなる閉曲線 S で囲まれた部分（境界を含む）は
a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形（u(a) = v(a) なら x = a の線分は1点に縮む）。曲線と縦の線分で
囲まれた図形の面積を出すときに答案で暗黙に使う。 -/
theorem closure_enclosed_arcs_segments {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    {a b : ℝ} (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (ha : u a ≤ v a) (hb : u b ≤ v b) {S : Set (ℝ × ℝ)}
    (hS : ∀ q, q ∈ S ↔ (q.1 ∈ Set.Icc a b ∧ (q.2 = u q.1 ∨ q.2 = v q.1)) ∨
      ((q.1 = a ∨ q.1 = b) ∧ q.2 ∈ Set.Icc (u q.1) (v q.1))) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  refine closure_enclosed_eq_between_of_graphs_segments hu hv hab huv ha hb (fun q hq ↦ ?_)
    (fun x hx ↦ (hS _).2 (Or.inl ⟨hx, Or.inl rfl⟩)) (fun x hx ↦ (hS _).2 (Or.inl ⟨hx, Or.inr rfl⟩))
    (fun q hx hy ↦ (hS q).2 (Or.inr ⟨hx, hy⟩)) fun p _ hp ↦ ?_
  · rcases (hS q).1 hq with ⟨-, h | h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · -- a ≤ x ≤ b の外では，縦の直線は S と交わらない
    refine not_isBounded_connectedComponentIn_of_above fun q hq hqp ↦ absurd ?_ hp
    rw [← hqp]
    rcases (hS q).1 hq with ⟨hx, -⟩ | ⟨h | h, -⟩
    · exact hx
    · rw [h]
      exact ⟨le_rfl, hab.le⟩
    · rw [h]
      exact ⟨hab.le, le_rfl⟩

/-- 閉曲線で囲まれた部分：u，v が連続で，a < x < b で u(x) < v(x)，x = a，b で u(x) = v(x) のとき，
2つの弧 y = u(x)，y = v(x)（a ≤ x ≤ b）からなる閉曲線 S で囲まれた部分（境界を含む）は
a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形。楕円や媒介変数表示の閉曲線を上側・下側のグラフに分けて
面積を出すときに答案で暗黙に使う。`closure_enclosed_arcs_segments` で両端の線分が1点に縮む場合。 -/
theorem closure_enclosed_arcs {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ}
    (hS : ∀ q, q ∈ S ↔ q.1 ∈ Set.Icc a b ∧ (q.2 = u q.1 ∨ q.2 = v q.1))
    (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x) (ha : u a = v a) (hb : u b = v b) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  refine closure_enclosed_arcs_segments hu hv hab huv ha.le hb.le fun q ↦ ?_
  rw [hS]
  -- x = a，b では u(x) ≤ y ≤ v(x) は y = u(x) と同じ
  refine ⟨Or.inl, ?_⟩
  rintro (h | ⟨hx, hy⟩)
  · exact h
  · have hy' : q.2 = u q.1 := by
      rcases hx with h | h <;> rw [h] at hy ⊢
      · exact le_antisymm (ha ▸ hy.2) hy.1
      · exact le_antisymm (hb ▸ hy.2) hy.1
    refine ⟨?_, Or.inl hy'⟩
    rcases hx with h | h <;> rw [h]
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩

/-! ### 2曲線が区間の内側でも交わるときの囲まれた部分

2曲線 y = u(x)，y = v(x) が x = a，b のほか a < x < b でも交わる（接する）とき，囲まれた部分は交点で
いくつかに分かれ，その各部分で上下が入れかわりうる。上下を決めずに，y が u(x) と v(x) の間にある
（`Set.uIoo`・`Set.uIcc`）a < x < b の部分として扱う。 -/

/-- a < x < b で連続な2曲線 y = u(x)，y = v(x) の間（上下を決めない。境界を除く）にある
a < x < b の部分は開集合。 -/
theorem isOpen_between_uIoo {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Ioo a b))
    (hv : ContinuousOn v (Set.Ioo a b)) :
    IsOpen {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} := by
  have hs : IsOpen (Prod.fst ⁻¹' Set.Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_Ioo.preimage continuous_fst
  have hmaps : Set.MapsTo Prod.fst (Prod.fst ⁻¹' Set.Ioo a b : Set (ℝ × ℝ)) (Set.Ioo a b) :=
    fun _ hp ↦ hp
  have hf : ContinuousOn
      (fun p : ℝ × ℝ ↦ (p.2 - u p.1 ⊓ v p.1, u p.1 ⊔ v p.1 - p.2))
      (Prod.fst ⁻¹' Set.Ioo a b) :=
    (continuousOn_snd.sub ((hu.inf hv).comp continuousOn_fst hmaps)).prodMk
      (((hu.sup hv).comp continuousOn_fst hmaps).sub continuousOn_snd)
  convert hf.isOpen_inter_preimage hs (isOpen_Ioi.prod isOpen_Ioi :
    IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) using 1
  ext p
  simp [Set.uIoo, sub_pos]

/-- S が a ≤ x ≤ b の範囲では2つのグラフ y = u(x)，y = v(x) の上にあるとき，2つのグラフの間
（上下を決めない。境界を除く）にある a < x < b の部分は S と交わらない。 -/
theorem between_uIoo_subset_compl {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (hS : ∀ q ∈ S, q.1 ∈ Set.Icc a b → q.2 = u q.1 ∨ q.2 = v q.1) :
    {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} ⊆ Sᶜ := by
  rintro q ⟨hx, hy⟩ hq
  rcases hS q hq (Set.Ioo_subset_Icc_self hx) with h | h <;> rw [h] at hy
  · exact Set.left_notMem_uIoo hy
  · exact Set.right_notMem_uIoo hy

/-- S が a ≤ x ≤ b の範囲の2つの弧 y = u(x)，y = v(x) を含み，x = a，b で u(x) = v(x) のとき，
a ≤ x ≤ b で y が u(x) と v(x) の間（境界を含む）にある点のうち S 上にないものは，a < x < b で
y が u(x) と v(x) の間（境界を除く）にある。 -/
theorem compl_inter_between_uIcc_subset {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (ha : u a = v a) (hb : u b = v b)
    (hSu : ∀ x ∈ Set.Icc a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Icc a b, (x, v x) ∈ S) :
    Sᶜ ∩ {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)} ⊆
      {p | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} := by
  rintro ⟨x, y⟩ ⟨hq, hx, hy⟩
  dsimp only at hx hy ⊢
  have hyu : y ≠ u x := fun h ↦ hq (h ▸ hSu x hx)
  have hyv : y ≠ v x := fun h ↦ hq (h ▸ hSv x hx)
  -- x = a，b では u(x) = v(x) だから，y は u(x) と v(x) の間にない
  have hend {c : ℝ} (hc : u c = v c) : x ≠ c := by
    rintro rfl
    rw [← hc, Set.uIcc_self] at hy
    exact hyu hy
  refine ⟨⟨lt_of_le_of_ne hx.1 (hend ha).symm, lt_of_le_of_ne hx.2 (hend hb)⟩, ?_⟩
  rcases Set.mem_uIcc.1 hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Set.mem_uIoo_of_lt (lt_of_le_of_ne h₁ hyu.symm) (lt_of_le_of_ne h₂ hyv)
  · exact Set.mem_uIoo_of_gt (lt_of_le_of_ne h₁ hyv.symm) (lt_of_le_of_ne h₂ hyu)

/-- S 上の点を除いた集合で p を含む連結成分は，p を含む部分 R（2曲線 y = u(x)，y = v(x) の間
（上下を決めない。境界を除く）にある a < x < b の部分）に一致する。ただし u，v は a ≤ x ≤ b で連続，
a < x < b で u(x) ≠ v(x)，x = a，b で u(x) = v(x) とし，S は a ≤ x ≤ b の範囲では2つのグラフの上に
あって，その範囲の2つの弧を含むとする。`connectedComponentIn_eq_regionBetween` で上下を決めない形。 -/
theorem connectedComponentIn_eq_between_uIoo {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hne : ∀ x ∈ Set.Ioo a b, u x ≠ v x) (ha : u a = v a) (hb : u b = v b)
    (hS : ∀ q ∈ S, q.1 ∈ Set.Icc a b → q.2 = u q.1 ∨ q.2 = v q.1)
    (hSu : ∀ x ∈ Set.Icc a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Icc a b, (x, v x) ∈ S)
    {p : ℝ × ℝ} (hp : p ∈ {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)}) :
    connectedComponentIn Sᶜ p = {p | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} := by
  have hc : IsPreconnected
      (regionBetween (fun x ↦ u x ⊓ v x) (fun x ↦ u x ⊔ v x) (Set.Ioo a b)) :=
    isPreconnected_regionBetween_of_continuousOn ((hu.inf hv).mono Set.Ioo_subset_Icc_self)
      ((hu.sup hv).mono Set.Ioo_subset_Icc_self) fun x hx ↦ inf_lt_sup.2 (hne x hx)
  exact connectedComponentIn_eq_of_isOpen
    (isOpen_between_uIoo (hu.mono Set.Ioo_subset_Icc_self) (hv.mono Set.Ioo_subset_Icc_self))
    (isClosed_between (hu.inf hv) (hu.sup hv))
    (fun q hq ↦ ⟨Set.Ioo_subset_Icc_self hq.1, Set.uIoo_subset_uIcc_self hq.2⟩)
    (between_uIoo_subset_compl hS) (compl_inter_between_uIcc_subset ha hb hSu hSv) hc hp

/-- 囲まれた部分の特定（2曲線が区間の内側でも交わる場合）：S 上にない点のうち，S を横切らずに行ける
範囲（Sᶜ の連結成分）が有界であるもの全体は，2曲線 y = u(x)，y = v(x) の間（上下を決めない。境界を
除く）にある a < x < b の部分に一致する。ただし u，v は a ≤ x ≤ b で連続，x = a，b で u(x) = v(x) と
し，S は a ≤ x ≤ b の範囲では2つのグラフの上にあって，その範囲の2つの弧を含み，x < a または x > b に
ある S 上にない点を含む Sᶜ の連結成分は有界でないとする。a < x < b で2曲線が交わる（接する）点では，
この部分は縦に切れている。 -/
theorem enclosed_eq_between_uIoo {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (ha : u a = v a) (hb : u b = v b)
    (hS : ∀ q ∈ S, q.1 ∈ Set.Icc a b → q.2 = u q.1 ∨ q.2 = v q.1)
    (hSu : ∀ x ∈ Set.Icc a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Icc a b, (x, v x) ∈ S)
    (hout : ∀ p, p ∉ S → p.1 ∉ Set.Icc a b →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hq, hbd⟩
    by_cases hx : x ∈ Set.Icc a b
    swap
    · exact absurd hbd (hout _ hq hx)
    -- 2つのグラフより上なら上へ，下なら下へ遠くへ行ける
    by_cases hy₁ : u x ⊔ v x < y
    · refine absurd hbd (not_isBounded_connectedComponentIn_of_above fun q hq' hqx ↦ ?_)
      dsimp only at hqx ⊢
      rcases hS q hq' (hqx ▸ hx) with h | h <;> rw [h, hqx]
      · exact le_sup_left.trans_lt hy₁
      · exact le_sup_right.trans_lt hy₁
    by_cases hy₂ : y < u x ⊓ v x
    · refine absurd hbd (not_isBounded_connectedComponentIn_of_below fun q hq' hqx ↦ ?_)
      dsimp only at hqx ⊢
      rcases hS q hq' (hqx ▸ hx) with h | h <;> rw [h, hqx]
      · exact hy₂.trans_le inf_le_left
      · exact hy₂.trans_le inf_le_right
    push Not at hy₁ hy₂
    exact compl_inter_between_uIcc_subset ha hb hSu hSv ⟨hq, hx, hy₂, hy₁⟩
  · intro hp
    refine ⟨between_uIoo_subset_compl hS hp, ?_⟩
    -- (x, y) を含む連結成分は2曲線の間の部分から出られない
    refine (isBounded_between_of_continuousOn (hu.inf hv) (hu.sup hv)).subset
      ((connectedComponentIn_subset_of_isOpen
        (isOpen_between_uIoo (hu.mono Set.Ioo_subset_Icc_self) (hv.mono Set.Ioo_subset_Icc_self))
        (isClosed_between (hu.inf hv) (hu.sup hv))
        (fun q hq ↦ ⟨Set.Ioo_subset_Icc_self hq.1, Set.uIoo_subset_uIcc_self hq.2⟩)
        (compl_inter_between_uIcc_subset ha hb hSu hSv) hp).trans fun q hq ↦ ?_)
    exact ⟨Set.Ioo_subset_Icc_self hq.1, Set.uIoo_subset_uIcc_self hq.2⟩

/-- 2曲線の間の部分に境界を含めたもの（2曲線が区間の内側でも交わる場合）：a < b で，a ≤ x ≤ b で
連続な2曲線 y = u(x)，y = v(x) が a < x < b では有限個の点でしか交わらない（接する点を含む）とき，
2曲線の間（上下を決めない。境界を除く）にある a < x < b の部分の閉包は，a ≤ x ≤ b で y が u(x) と
v(x) の間（境界を含む）にある部分。`closure_regionBetween` で上下を決めない形。 -/
theorem closure_between_uIoo {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b)) (hab : a < b)
    (hfin : {x | x ∈ Set.Ioo a b ∧ u x = v x}.Finite) :
    closure {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)} := by
  apply Set.Subset.antisymm
  · exact closure_minimal
      (fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, Set.uIoo_subset_uIcc_self hp.2⟩)
      (isClosed_between (hu.inf hv) (hu.sup hv))
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    -- y = (1 - t)(u(x) ⊓ v(x)) + t(u(x) ⊔ v(x))（0 ≤ t ≤ 1）と表し，(x, t) を，a < x < b で
    -- 2曲線が交わらない x と 0 < t < 1 の点で近づける
    dsimp only at hx hy
    change y ∈ Set.Icc (u x ⊓ v x) (u x ⊔ v x) at hy
    rw [← segment_eq_Icc inf_le_sup, segment_eq_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    set D := Set.Ioo a b ∩ {x | x ∈ Set.Ioo a b ∧ u x = v x}ᶜ with hD
    -- 交点は有限個だから，交点を除いても a ≤ x ≤ b の点に近づける
    have hDc : closure D = Set.Icc a b := by
      apply Set.Subset.antisymm
      · rw [← closure_Ioo hab.ne]
        exact closure_mono Set.inter_subset_left
      · rw [← closure_Ioo hab.ne]
        exact closure_minimal ((hfin.countable.dense_compl ℝ).open_subset_closure_inter
          isOpen_Ioo) isClosed_closure
    have hcl : closure (D ×ˢ Set.Ioo (0 : ℝ) 1) = Set.Icc a b ×ˢ Set.Icc 0 1 := by
      rw [closure_prod_eq, hDc, closure_Ioo zero_ne_one]
    have hmaps₀ : Set.MapsTo Prod.fst (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc a b) :=
      fun _ hq ↦ hq.1
    have hm := (hu.inf hv).comp continuousOn_fst hmaps₀
    have hM := (hu.sup hv).comp continuousOn_fst hmaps₀
    have hφ : ContinuousOn
        (fun q : ℝ × ℝ ↦ (q.1, (1 - q.2) • (u q.1 ⊓ v q.1) + q.2 • (u q.1 ⊔ v q.1)))
        (closure (D ×ˢ Set.Ioo (0 : ℝ) 1)) := by
      rw [hcl]
      exact continuousOn_fst.prodMk (((continuousOn_const.sub continuousOn_snd).smul hm).add
        (continuousOn_snd.smul hM))
    have hmaps : Set.MapsTo
        (fun q : ℝ × ℝ ↦ (q.1, (1 - q.2) • (u q.1 ⊓ v q.1) + q.2 • (u q.1 ⊔ v q.1)))
        (D ×ˢ Set.Ioo 0 1) {p | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} := by
      rintro ⟨x, t⟩ ⟨⟨hx, hxZ⟩, ht₀, ht₁⟩
      have h := inf_lt_sup.2 fun h ↦ hxZ ⟨hx, h⟩
      dsimp only at ht₀ ht₁ ⊢
      refine ⟨hx, ?_⟩
      change _ ∈ Set.Ioo (u x ⊓ v x) (u x ⊔ v x)
      constructor <;> simp only [smul_eq_mul] <;> nlinarith
    have hxt : (x, t) ∈ closure (D ×ˢ Set.Ioo (0 : ℝ) 1) := by
      rw [hcl]
      exact ⟨hx, ht⟩
    exact closure_mono (Set.image_subset_iff.2 hmaps) (hφ.image_closure ⟨_, hxt, rfl⟩)

/-- 2曲線で囲まれた図形（境界を含む。2曲線が区間の内側でも交わる場合）：S で囲まれた部分（境界を
含む）は，a ≤ x ≤ b で y が u(x) と v(x) の間（境界を含む）にある部分に一致する。ただし a < b，
u，v は a ≤ x ≤ b で連続，x = a，b で u(x) = v(x)，a < x < b での2曲線の交点（接点を含む）は有限個とし，
S は a ≤ x ≤ b の範囲では2つのグラフの上にあって，その範囲の2つの弧を含み，x < a または x > b に
ある S 上にない点を含む Sᶜ の連結成分は有界でないとする。`closure_enclosed_eq_between_of_graphs` で
2曲線の上下が入れかわってもよい形。 -/
theorem closure_enclosed_eq_between_uIcc {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) (hab : a < b)
    (ha : u a = v a) (hb : u b = v b) (hfin : {x | x ∈ Set.Ioo a b ∧ u x = v x}.Finite)
    (hS : ∀ q ∈ S, q.1 ∈ Set.Icc a b → q.2 = u q.1 ∨ q.2 = v q.1)
    (hSu : ∀ x ∈ Set.Icc a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Icc a b, (x, v x) ∈ S)
    (hout : ∀ p, p ∉ S → p.1 ∉ Set.Icc a b →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)} := by
  rw [enclosed_eq_between_uIoo hu hv ha hb hS hSu hSv hout, closure_between_uIoo hu hv hab hfin]

/-- 2つのグラフで囲まれた部分（2曲線が区間の内側でも交わる場合）：u，v が連続で，a < b，x = a，b で
u(x) = v(x)，a < x < b での2曲線の交点（接点を含む）は有限個，x < a，x > b で u(x) ≠ v(x) のとき，
2つのグラフ y = u(x)，y = v(x) の和集合 S で囲まれた部分（境界を含む）は，a ≤ x ≤ b で y が u(x) と
v(x) の間（境界を含む）にある部分。囲まれた部分が交点で分かれる2曲線について，面積を出すときに答案で
暗黙に使う。`closure_enclosed_eq_between_uIcc` で S が2つのグラフ全体の場合。 -/
theorem closure_enclosed_graph_union_graph_uIcc {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hS : ∀ q, q ∈ S ↔ q.2 = u q.1 ∨ q.2 = v q.1)
    {a b : ℝ} (hab : a < b) (ha : u a = v a) (hb : u b = v b)
    (hfin : {x | x ∈ Set.Ioo a b ∧ u x = v x}.Finite) (hne : ∀ x, x ∉ Set.Icc a b → u x ≠ v x) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)} :=
  closure_enclosed_eq_between_uIcc hu.continuousOn hv.continuousOn hab ha hb hfin
    (fun q hq _ ↦ (hS q).1 hq) (fun _ _ ↦ (hS _).2 (Or.inl rfl)) (fun _ _ ↦ (hS _).2 (Or.inr rfl))
    fun _ hq hx ↦ not_isBounded_connectedComponentIn_graph_union_graph hu hv hS hne hq hx

/-- 2つの弧で囲まれた部分（2曲線が区間の内側でも交わる場合）：u，v が a ≤ x ≤ b で連続で，a < b，
x = a，b で u(x) = v(x)，a < x < b での2曲線の交点（接点を含む）は有限個のとき，2つの弧 y = u(x)，
y = v(x)（a ≤ x ≤ b）の和集合 S で囲まれた部分（境界を含む）は，a ≤ x ≤ b で y が u(x) と v(x) の間
（境界を含む）にある部分。`closure_enclosed_eq_between_uIcc` で S が2つの弧の場合。 -/
theorem closure_enclosed_arcs_uIcc {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hS : ∀ q, q ∈ S ↔ q.1 ∈ Set.Icc a b ∧ (q.2 = u q.1 ∨ q.2 = v q.1))
    (hab : a < b) (ha : u a = v a) (hb : u b = v b)
    (hfin : {x | x ∈ Set.Ioo a b ∧ u x = v x}.Finite) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)} :=
  closure_enclosed_eq_between_uIcc hu hv hab ha hb hfin (fun q hq _ ↦ ((hS q).1 hq).2)
    (fun _ hx ↦ (hS _).2 ⟨hx, Or.inl rfl⟩) (fun _ hx ↦ (hS _).2 ⟨hx, Or.inr rfl⟩)
    -- a ≤ x ≤ b の外では，縦の直線は S と交わらない
    fun _ _ hp ↦ not_isBounded_connectedComponentIn_of_above fun q hq hqp ↦
      absurd (hqp ▸ ((hS q).1 hq).1) hp

/-- 2曲線で囲まれた部分の全体（2曲線が区間の内側の1点でも交わる場合）：Sᶜ の有界な連結成分の閉包の
全体は，a ≤ x ≤ c と c ≤ x ≤ b のそれぞれで y が u(x) と v(x) の間（境界を含む）にある2つの部分。
ただし a < c < b，u，v は a ≤ x ≤ b で連続，x = a，c，b で u(x) = v(x)，a < x < b のその他の x で
u(x) ≠ v(x) とし，S は a ≤ x ≤ b の範囲では2つのグラフの上にあって，その範囲の2つの弧を含み，
x < a または x > b にある S 上にない点を含む Sᶜ の連結成分は有界でないとする。 -/
theorem setOf_closure_connectedComponentIn_eq_pair {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b c : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hac : a < c) (hcb : c < b) (ha : u a = v a) (hc : u c = v c) (hb : u b = v b)
    (hne : ∀ x ∈ Set.Ioo a b, x ≠ c → u x ≠ v x)
    (hS : ∀ q ∈ S, q.1 ∈ Set.Icc a b → q.2 = u q.1 ∨ q.2 = v q.1)
    (hSu : ∀ x ∈ Set.Icc a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Icc a b, (x, v x) ∈ S)
    (hout : ∀ p, p ∉ S → p.1 ∉ Set.Icc a b →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    {U | ∃ p ∈ Sᶜ, Bornology.IsBounded (connectedComponentIn Sᶜ p) ∧
        U = closure (connectedComponentIn Sᶜ p)} =
      {{p | p.1 ∈ Set.Icc a c ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)},
        {p | p.1 ∈ Set.Icc c b ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)}} := by
  -- a' ≤ x ≤ b'（[a, c] または [c, b]）で2曲線の間にある部分の点 p を含む連結成分は，その部分
  have hpiece {a' b' : ℝ} (hsub : Set.Icc a' b' ⊆ Set.Icc a b) (hab' : a' < b')
      (ha' : u a' = v a') (hb' : u b' = v b') (hne' : ∀ x ∈ Set.Ioo a' b', u x ≠ v x)
      {p : ℝ × ℝ} (hp : p ∈ {p : ℝ × ℝ | p.1 ∈ Set.Ioo a' b' ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)}) :
      p ∈ Sᶜ ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p) ∧
        closure (connectedComponentIn Sᶜ p) =
          {p | p.1 ∈ Set.Icc a' b' ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)} := by
    have hS' : ∀ q ∈ S, q.1 ∈ Set.Icc a' b' → q.2 = u q.1 ∨ q.2 = v q.1 :=
      fun q hq hx ↦ hS q hq (hsub hx)
    rw [connectedComponentIn_eq_between_uIoo (hu.mono hsub) (hv.mono hsub) hne' ha' hb' hS'
      (fun x hx ↦ hSu x (hsub hx)) (fun x hx ↦ hSv x (hsub hx)) hp,
      closure_between_uIoo (hu.mono hsub) (hv.mono hsub) hab'
        (Set.finite_empty.subset fun x hx ↦ hne' x hx.1 hx.2)]
    exact ⟨between_uIoo_subset_compl hS' hp,
      (isBounded_between_of_continuousOn ((hu.mono hsub).inf (hv.mono hsub))
        ((hu.mono hsub).sup (hv.mono hsub))).subset
        fun q hq ↦ ⟨Set.Ioo_subset_Icc_self hq.1, Set.uIoo_subset_uIcc_self hq.2⟩, rfl⟩
  -- その部分には点がある：x = (a' + b')/2，y = (u(x) + v(x))/2
  have hmem {a' b' : ℝ} (hab' : a' < b') (hne' : ∀ x ∈ Set.Ioo a' b', u x ≠ v x) :
      ((a' + b') / 2, (u ((a' + b') / 2) + v ((a' + b') / 2)) / 2) ∈
        {p : ℝ × ℝ | p.1 ∈ Set.Ioo a' b' ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} := by
    have hx : (a' + b') / 2 ∈ Set.Ioo a' b' := ⟨by linarith, by linarith⟩
    refine ⟨hx, ?_⟩
    rcases lt_or_gt_of_ne (hne' _ hx) with h | h
    · exact Set.mem_uIoo_of_lt (by linarith) (by linarith)
    · exact Set.mem_uIoo_of_gt (by linarith) (by linarith)
  have hsub₁ : Set.Icc a c ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hcb.le
  have hsub₂ : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hac.le
  have hne₁ : ∀ x ∈ Set.Ioo a c, u x ≠ v x := fun x hx ↦ hne x ⟨hx.1, hx.2.trans hcb⟩ hx.2.ne
  have hne₂ : ∀ x ∈ Set.Ioo c b, u x ≠ v x := fun x hx ↦ hne x ⟨hac.trans hx.1, hx.2⟩ hx.1.ne'
  ext U
  constructor
  · rintro ⟨p, hp, hbd, rfl⟩
    -- p は2曲線の間の a < x < b の部分にあり，x = c では u(x) = v(x) だから x ≠ c
    obtain ⟨hx, hy⟩ := (enclosed_eq_between_uIoo hu hv ha hb hS hSu hSv hout).subset ⟨hp, hbd⟩
    rcases lt_trichotomy p.1 c with h | h | h
    · exact Or.inl (hpiece hsub₁ hac ha hc hne₁ ⟨⟨hx.1, h⟩, hy⟩).2.2
    · rw [h, hc, Set.uIoo_self] at hy
      exact absurd hy (Set.notMem_empty _)
    · exact Or.inr (hpiece hsub₂ hcb hc hb hne₂ ⟨⟨h, hx.2⟩, hy⟩).2.2
  · rintro (rfl | rfl)
    · obtain ⟨h₁, h₂, h₃⟩ := hpiece hsub₁ hac ha hc hne₁ (hmem hac hne₁)
      exact ⟨_, h₁, h₂, h₃.symm⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hpiece hsub₂ hcb hc hb hne₂ (hmem hcb hne₂)
      exact ⟨_, h₁, h₂, h₃.symm⟩

/-- 2つのグラフで囲まれた部分の全体（2曲線が区間の内側の1点でも交わる場合）：u，v が連続で，
a < c < b，x = a，c，b で u(x) = v(x)，それ以外の x で u(x) ≠ v(x) のとき，2つのグラフ y = u(x)，
y = v(x) の和集合 S について，Sᶜ の有界な連結成分の閉包の全体は，a ≤ x ≤ c と c ≤ x ≤ b のそれぞれで
y が u(x) と v(x) の間（境界を含む）にある2つの部分。3点で交わる2曲線で囲まれた2つの部分を，答案で
暗黙に2曲線の間の部分として扱うときに使う。`setOf_closure_connectedComponentIn_eq_pair` で S が
2つのグラフ全体の場合。 -/
theorem setOf_closure_connectedComponentIn_graph_union_graph {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hS : ∀ q, q ∈ S ↔ q.2 = u q.1 ∨ q.2 = v q.1)
    {a b c : ℝ} (hac : a < c) (hcb : c < b) (ha : u a = v a) (hc : u c = v c) (hb : u b = v b)
    (hne : ∀ x ∈ Set.Ioo a b, x ≠ c → u x ≠ v x) (hne' : ∀ x, x ∉ Set.Icc a b → u x ≠ v x) :
    {U | ∃ p ∈ Sᶜ, Bornology.IsBounded (connectedComponentIn Sᶜ p) ∧
        U = closure (connectedComponentIn Sᶜ p)} =
      {{p | p.1 ∈ Set.Icc a c ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)},
        {p | p.1 ∈ Set.Icc c b ∧ p.2 ∈ Set.uIcc (u p.1) (v p.1)}} :=
  setOf_closure_connectedComponentIn_eq_pair hu.continuousOn hv.continuousOn hac hcb ha hc hb hne
    (fun q hq _ ↦ (hS q).1 hq) (fun _ _ ↦ (hS _).2 (Or.inl rfl)) (fun _ _ ↦ (hS _).2 (Or.inr rfl))
    fun _ hq hx ↦ not_isBounded_connectedComponentIn_graph_union_graph hu hv hS hne' hq hx

/-! ### 座標平面の囲まれた部分の言い換え -/

/-- 囲まれた部分は連続な線形同型で移る：連続な線形同型 e : E → F による，B で囲まれた部分
（B 上にない点のうち，Bᶜ の連結成分が有界なもの全体の閉包）の逆像は，e⁻¹(B) で囲まれた部分。 -/
theorem preimage_closure_enclosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (B : Set F) :
    e ⁻¹' closure {P | P ∉ B ∧ Bornology.IsBounded (connectedComponentIn Bᶜ P)} =
      closure {p | p ∉ e ⁻¹' B ∧ Bornology.IsBounded (connectedComponentIn (e ⁻¹' B)ᶜ p)} := by
  rw [← ContinuousLinearEquiv.coe_toHomeomorph, e.toHomeomorph.preimage_closure,
    ContinuousLinearEquiv.coe_toHomeomorph]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun hp ↦ ?_
  have h : connectedComponentIn Bᶜ (e p) = e '' connectedComponentIn (e ⁻¹' B)ᶜ p := by
    have := e.toHomeomorph.image_connectedComponentIn (s := (e ⁻¹' B)ᶜ) hp
    rw [← Set.preimage_compl] at this
    simp only [ContinuousLinearEquiv.coe_toHomeomorph] at this
    rw [Set.image_preimage_eq _ e.surjective] at this
    rw [← Set.preimage_compl, this]
  rw [h]
  constructor
  · intro hb
    have := e.antilipschitzWith.isBounded_preimage hb
    rwa [Set.preimage_image_eq _ e.injective] at this
  · exact e.lipschitzWith.isBounded_image

/-- 座標平面の囲まれた部分は `ℝ × ℝ` で考えてよい：平面の点 (x, y) を `ℝ × ℝ` の元 (x, y) と
みなしても，B で囲まれた部分（B 上にない点のうち，Bᶜ の連結成分が有界なもの全体の閉包）は変わらない。
`preimage_closure_enclosed` で e が (x, y) ↦ (x, y) の場合。 -/
theorem preimage_toLp_fin_two_closure_enclosed (B : Set (EuclideanSpace ℝ (Fin 2))) :
    (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ⁻¹'
        closure {P | P ∉ B ∧ Bornology.IsBounded (connectedComponentIn Bᶜ P)} =
      closure {p | p ∉ (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ⁻¹' B ∧
        Bornology.IsBounded (connectedComponentIn
          ((fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) ⁻¹' B)ᶜ p)} :=
  preimage_closure_enclosed
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm) B

/-! ### 3直線で囲まれた三角形 -/

/-- 平行でない2直線 a₁x + b₁y = c₁，a₂x + b₂y = c₂ の交点はただ1つ：2点 X, Y で a₁x + b₁y の値も
a₂x + b₂y の値も等しければ X = Y。 -/
theorem eq_of_lines_eq {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ * b₂ ≠ a₂ * b₁) {X Y : ℝ × ℝ}
    (h₁ : a₁ * X.1 + b₁ * X.2 = a₁ * Y.1 + b₁ * Y.2)
    (h₂ : a₂ * X.1 + b₂ * X.2 = a₂ * Y.1 + b₂ * Y.2) : X = Y := by
  have hd : a₁ * b₂ - a₂ * b₁ ≠ 0 := sub_ne_zero.2 h
  have e₁ : (a₁ * b₂ - a₂ * b₁) * (X.1 - Y.1) = 0 := by linear_combination b₂ * h₁ - b₁ * h₂
  have e₂ : (a₁ * b₂ - a₂ * b₁) * (X.2 - Y.2) = 0 := by linear_combination a₁ * h₂ - a₂ * h₁
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 e₁).resolve_left hd))
    (sub_eq_zero.1 ((mul_eq_zero.1 e₂).resolve_left hd))

/-- 直線 ax + by = c 上にない点 p と，直線に関して p と同じ側にない点 V（直線上の点を含む）について，
p から V と反対の向きに伸ばした半直線 {p + t(p - V) | t ≥ 0} は直線と交わらない。 -/
theorem ray_not_mem_line {a b c : ℝ} {p V : ℝ × ℝ} (hp : a * p.1 + b * p.2 ≠ c)
    (hV : (a * V.1 + b * V.2 - c) * (a * p.1 + b * p.2 - c) ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    a * (p.1 + t * (p.1 - V.1)) + b * (p.2 + t * (p.2 - V.2)) ≠ c := by
  intro h
  have hu := pow_pos (abs_pos.2 (sub_ne_zero.2 hp)) 2
  rw [sq_abs] at hu
  have e : (a * p.1 + b * p.2 - c) ^ 2 + t * (a * p.1 + b * p.2 - c) ^ 2 -
      t * ((a * V.1 + b * V.2 - c) * (a * p.1 + b * p.2 - c)) = 0 := by
    linear_combination (a * p.1 + b * p.2 - c) * h
  nlinarith [mul_nonneg ht (sq_nonneg (a * p.1 + b * p.2 - c)),
    mul_nonpos_of_nonneg_of_nonpos ht hV]

/-- 3直線の和集合 S 上にない点 p と，p と異なる点 V が，どの直線に関しても p と同じ側にない
（直線上を含む）ならば，S 上の点を除いた集合で p を含む連結成分は有界でない（p から V と反対の向きに
伸ばした半直線が S と交わらない）。 -/
theorem not_isBounded_of_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ} {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {p V : ℝ × ℝ} (hp : p ∉ S) (hpV : p ≠ V)
    (h₁ : (a₁ * V.1 + b₁ * V.2 - c₁) * (a₁ * p.1 + b₁ * p.2 - c₁) ≤ 0)
    (h₂ : (a₂ * V.1 + b₂ * V.2 - c₂) * (a₂ * p.1 + b₂ * p.2 - c₂) ≤ 0)
    (h₃ : (a₃ * V.1 + b₃ * V.2 - c₃) * (a₃ * p.1 + b₃ * p.2 - c₃) ≤ 0) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  subst hS
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hp
  obtain ⟨⟨hp₁, hp₂⟩, hp₃⟩ := hp
  refine not_isBounded_connectedComponentIn_of_ray (v := p - V) (sub_ne_zero.2 hpV) fun t ht ↦ ?_
  simp only [Prod.fst_sub, Prod.snd_sub, Set.mem_union, Set.mem_ofPred_eq, not_or]
  exact ⟨⟨ray_not_mem_line hp₁ h₁ ht, ray_not_mem_line hp₂ h₂ ht⟩, ray_not_mem_line hp₃ h₃ ht⟩

/-- 3直線の和集合 S について，各直線に関して符号 d₁, d₂, d₃ の側にある点は S 上にない。 -/
theorem notMem_of_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ} {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {d₁ d₂ d₃ : ℝ} {p : ℝ × ℝ}
    (hp : 0 < (a₁ * p.1 + b₁ * p.2 - c₁) * d₁ ∧ 0 < (a₂ * p.1 + b₂ * p.2 - c₂) * d₂ ∧
      0 < (a₃ * p.1 + b₃ * p.2 - c₃) * d₃) :
    p ∉ S := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  subst hS
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [h, sub_self, zero_mul] at hp₁; exact lt_irrefl _ hp₁
  · rw [h, sub_self, zero_mul] at hp₂; exact lt_irrefl _ hp₂
  · rw [h, sub_self, zero_mul] at hp₃; exact lt_irrefl _ hp₃

/-- 3直線の和集合 S について，各直線に関して p が符号 d₁, d₂, d₃ の側にあるならば，S 上の点を除いた
集合で p を含む連結成分の点もすべて同じ側にある（直線を横切らなければ側は変わらない）。 -/
theorem connectedComponentIn_subset_of_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ}
    {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {d₁ d₂ d₃ : ℝ} {p : ℝ × ℝ}
    (hp : 0 < (a₁ * p.1 + b₁ * p.2 - c₁) * d₁ ∧ 0 < (a₂ * p.1 + b₂ * p.2 - c₂) * d₂ ∧
      0 < (a₃ * p.1 + b₃ * p.2 - c₃) * d₃) :
    connectedComponentIn Sᶜ p ⊆ {X | 0 < (a₁ * X.1 + b₁ * X.2 - c₁) * d₁ ∧
      0 < (a₂ * X.1 + b₂ * X.2 - c₂) * d₂ ∧ 0 < (a₃ * X.1 + b₃ * X.2 - c₃) * d₃} := by
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  have hd₁ : d₁ ≠ 0 := by rintro rfl; simp at hp₁
  have hd₂ : d₂ ≠ 0 := by rintro rfl; simp at hp₂
  have hd₃ : d₃ ≠ 0 := by rintro rfl; simp at hp₃
  have hpS : p ∈ Sᶜ := notMem_of_three_lines hS ⟨hp₁, hp₂, hp₃⟩
  have hU : IsOpen {X : ℝ × ℝ | 0 < (a₁ * X.1 + b₁ * X.2 - c₁) * d₁ ∧
      0 < (a₂ * X.1 + b₂ * X.2 - c₂) * d₂ ∧ 0 < (a₃ * X.1 + b₃ * X.2 - c₃) * d₃} :=
    (isOpen_lt continuous_const (by fun_prop)).and
      ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt continuous_const (by fun_prop)))
  have hV : IsOpen ({X : ℝ × ℝ | (a₁ * X.1 + b₁ * X.2 - c₁) * d₁ < 0} ∪
      {X | (a₂ * X.1 + b₂ * X.2 - c₂) * d₂ < 0} ∪ {X | (a₃ * X.1 + b₃ * X.2 - c₃) * d₃ < 0}) :=
    ((isOpen_lt (by fun_prop) continuous_const).union
      (isOpen_lt (by fun_prop) continuous_const)).union (isOpen_lt (by fun_prop) continuous_const)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV ?_ ?_
    ⟨p, mem_connectedComponentIn hpS, hp₁, hp₂, hp₃⟩
  · refine Set.disjoint_left.2 fun X ⟨h₁, h₂, h₃⟩ h ↦ ?_
    rcases h with (h | h) | h
    · exact lt_asymm h₁ h
    · exact lt_asymm h₂ h
    · exact lt_asymm h₃ h
  · intro X hX
    replace hX := connectedComponentIn_subset _ _ hX
    subst hS
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hX ⊢
    obtain ⟨⟨hX₁, hX₂⟩, hX₃⟩ := hX
    have e₁ := mul_ne_zero (sub_ne_zero.2 hX₁) hd₁
    have e₂ := mul_ne_zero (sub_ne_zero.2 hX₂) hd₂
    have e₃ := mul_ne_zero (sub_ne_zero.2 hX₃) hd₃
    rcases e₁.lt_or_gt with h₁ | h₁
    · exact Or.inr (Or.inl (Or.inl h₁))
    rcases e₂.lt_or_gt with h₂ | h₂
    · exact Or.inr (Or.inl (Or.inr h₂))
    rcases e₃.lt_or_gt with h₃ | h₃
    · exact Or.inr (Or.inr h₃)
    exact Or.inl ⟨h₁, h₂, h₃⟩

/-- 直線 ax + by = c の片側（境界を含む）{(ax + by - c)d ≥ 0} は凸。 -/
theorem convex_halfPlane (a b c d : ℝ) :
    Convex ℝ {X : ℝ × ℝ | 0 ≤ (a * X.1 + b * X.2 - c) * d} := by
  have h : IsLinearMap ℝ fun X : ℝ × ℝ ↦ (a * X.1 + b * X.2) * d :=
    ⟨fun X Y ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun s X ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩
  simpa [sub_mul] using convex_halfSpace_ge h (c * d)

/-- 直線 ax + by = c（(a, b) ≠ (0, 0)）の片側 {(ax + by - c)d ≥ 0}（d ≠ 0）の内部の点は，
直線上にない。 -/
theorem pos_of_mem_interior_halfPlane {a b c d : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (hd : d ≠ 0)
    {X : ℝ × ℝ} (hX : X ∈ interior {Y : ℝ × ℝ | 0 ≤ (a * Y.1 + b * Y.2 - c) * d}) :
    0 < (a * X.1 + b * X.2 - c) * d := by
  have h₀ : 0 ≤ (a * X.1 + b * X.2 - c) * d := interior_subset hX
  refine h₀.lt_of_ne fun h ↦ ?_
  -- 直線の法線の向き (ad, bd) と逆に少しずらした点も内部にあるが，反対側に出る
  have hpre : (fun ε : ℝ ↦ X - ε • (a * d, b * d)) ⁻¹'
      interior {Y : ℝ × ℝ | 0 ≤ (a * Y.1 + b * Y.2 - c) * d} ∈ nhds 0 :=
    (by fun_prop : Continuous fun ε : ℝ ↦ X - ε • (a * d, b * d)).continuousAt.preimage_mem_nhds
      (by simpa using isOpen_interior.mem_nhds hX)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hmem := interior_subset (hball (show r / 2 ∈ Metric.ball (0 : ℝ) r by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith))
  simp only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk,
    smul_eq_mul] at hmem
  have hab' : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with hab | hab
    · have := pow_pos (abs_pos.2 hab) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 hab) 2; rw [sq_abs] at this; positivity
  have hd' : 0 < d ^ 2 := by have := pow_pos (abs_pos.2 hd) 2; rwa [sq_abs] at this
  have e : (a * (X.1 - r / 2 * (a * d)) + b * (X.2 - r / 2 * (b * d)) - c) * d =
      -(r / 2 * ((a ^ 2 + b ^ 2) * d ^ 2)) := by linear_combination h.symm
  rw [e] at hmem
  have : 0 < r / 2 * ((a ^ 2 + b ^ 2) * d ^ 2) := by positivity
  linarith

/-- 三角形 ABC の頂点 A が直線 a₂x + b₂y = c₂，a₃x + b₃y = c₃（平行でない）の交点，B, C がそれぞれ
a₃x + b₃y = c₃，a₂x + b₂y = c₂ 上の点で，直線 a₁x + b₁y = c₁ が B, C を通るとする。点 X が
3直線のそれぞれに関して，その直線上にない頂点と同じ側にあれば，X は三角形 ABC に含まれる
（X = (1 - s - t)A + sB + tC，s, t, 1 - s - t > 0）。 -/
theorem mem_convexHull_of_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ}
    (h₂₃ : a₂ * b₃ ≠ a₃ * b₂) {A B C : ℝ × ℝ}
    (hA₂ : a₂ * A.1 + b₂ * A.2 = c₂) (hA₃ : a₃ * A.1 + b₃ * A.2 = c₃)
    (hB₁ : a₁ * B.1 + b₁ * B.2 = c₁) (hB₃ : a₃ * B.1 + b₃ * B.2 = c₃)
    (hC₁ : a₁ * C.1 + b₁ * C.2 = c₁) (hC₂ : a₂ * C.1 + b₂ * C.2 = c₂) {X : ℝ × ℝ}
    (hX : 0 < (a₁ * X.1 + b₁ * X.2 - c₁) * (a₁ * A.1 + b₁ * A.2 - c₁) ∧
      0 < (a₂ * X.1 + b₂ * X.2 - c₂) * (a₂ * B.1 + b₂ * B.2 - c₂) ∧
      0 < (a₃ * X.1 + b₃ * X.2 - c₃) * (a₃ * C.1 + b₃ * C.2 - c₃)) :
    X ∈ convexHull ℝ {A, B, C} := by
  obtain ⟨hX₁, hX₂, hX₃⟩ := hX
  have hD₂ : a₂ * B.1 + b₂ * B.2 - c₂ ≠ 0 := by rintro h; rw [h, mul_zero] at hX₂; exact hX₂.false
  have hD₃ : a₃ * C.1 + b₃ * C.2 - c₃ ≠ 0 := by rintro h; rw [h, mul_zero] at hX₃; exact hX₃.false
  obtain ⟨s, hs⟩ : ∃ s, s * (a₂ * B.1 + b₂ * B.2 - c₂) = a₂ * X.1 + b₂ * X.2 - c₂ :=
    ⟨_, div_mul_cancel₀ _ hD₂⟩
  obtain ⟨t, ht⟩ : ∃ t, t * (a₃ * C.1 + b₃ * C.2 - c₃) = a₃ * X.1 + b₃ * X.2 - c₃ :=
    ⟨_, div_mul_cancel₀ _ hD₃⟩
  have hs0 : 0 < s := by
    rw [← hs, mul_assoc] at hX₂
    exact pos_of_mul_pos_left hX₂ (mul_self_nonneg _)
  have ht0 : 0 < t := by
    rw [← ht, mul_assoc] at hX₃
    exact pos_of_mul_pos_left hX₃ (mul_self_nonneg _)
  -- X = (1 - s - t)A + sB + tC（2本目と3本目の式の値が一致するので）
  have hXe : X = (1 - s - t) • A + s • B + t • C := by
    refine eq_of_lines_eq h₂₃ ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination -((1 - s - t) * hA₂ + t * hC₂ + hs)
    · linear_combination -((1 - s - t) * hA₃ + s * hB₃ + ht)
  -- 1本目の式の値から 1 - s - t > 0
  have hr : a₁ * X.1 + b₁ * X.2 - c₁ = (1 - s - t) * (a₁ * A.1 + b₁ * A.2 - c₁) := by
    rw [hXe]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination s * hB₁ + t * hC₁
  have hr0 : 0 < 1 - s - t := by
    rw [hr, mul_assoc] at hX₁
    exact pos_of_mul_pos_left hX₁ (mul_self_nonneg _)
  have hst : 0 < s + t := by positivity
  have hA : A ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hB : B ∈ convexHull ℝ {A, B, C} :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hC : C ∈ convexHull ℝ {A, B, C} :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hBC : (s / (s + t)) • B + (t / (s + t)) • C ∈ convexHull ℝ {A, B, C} :=
    convex_convexHull ℝ _ hB hC (by positivity) (by positivity) (by field_simp)
  have hmem := convex_convexHull ℝ _ hA hBC hr0.le hst.le
    (by ring)
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hst.ne', mul_div_cancel₀ _ hst.ne',
    ← add_assoc, ← hXe] at hmem

/-- 3直線で囲まれた三角形：どの2本も交わる（平行でない）3直線 aᵢx + bᵢy = cᵢ（i = 1, 2, 3）の
和集合 S について，S 上にない点のうち，S 上の点を除いた集合で属する連結成分が有界なもの全体は，
3交点を頂点とする三角形の内部（3本が1点で交わるときは空）。A は2本目と3本目，B は1本目と3本目，
C は1本目と2本目の交点。 -/
theorem enclosed_three_lines_eq_interior_convexHull {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ}
    (h₁₂ : a₁ * b₂ ≠ a₂ * b₁) (h₁₃ : a₁ * b₃ ≠ a₃ * b₁) (h₂₃ : a₂ * b₃ ≠ a₃ * b₂)
    {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {A B C : ℝ × ℝ}
    (hA₂ : a₂ * A.1 + b₂ * A.2 = c₂) (hA₃ : a₃ * A.1 + b₃ * A.2 = c₃)
    (hB₁ : a₁ * B.1 + b₁ * B.2 = c₁) (hB₃ : a₃ * B.1 + b₃ * B.2 = c₃)
    (hC₁ : a₁ * C.1 + b₁ * C.2 = c₁) (hC₂ : a₂ * C.1 + b₂ * C.2 = c₂) :
    {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      interior (convexHull ℝ {A, B, C}) := by
  have hAS : A ∈ S := by rw [hS]; exact Or.inl (Or.inr hA₂)
  by_cases hA₁ : a₁ * A.1 + b₁ * A.2 = c₁
  · -- 3本が1点 A で交わるとき：B = C = A で，どの点からも S と交わらない半直線が出る
    have hB : B = A := eq_of_lines_eq h₁₃ (hB₁.trans hA₁.symm) (hB₃.trans hA₃.symm)
    have hC : C = A := eq_of_lines_eq h₁₂ (hC₁.trans hA₁.symm) (hC₂.trans hA₂.symm)
    subst hB hC
    rw [Set.insert_eq_of_mem (Set.mem_insert _ _), Set.pair_eq_singleton, convexHull_singleton,
      interior_singleton]
    refine Set.eq_empty_of_forall_notMem fun p ⟨hp, hb⟩ ↦
      not_isBounded_of_three_lines hS hp (fun h ↦ hp (h ▸ hAS)) ?_ ?_ ?_ hb
    · rw [hA₁, sub_self, zero_mul]
    · rw [hA₂, sub_self, zero_mul]
    · rw [hA₃, sub_self, zero_mul]
  -- 3本が1点で交わらないとき：各頂点はその対辺の直線上にない
  have hD₁ : a₁ * A.1 + b₁ * A.2 - c₁ ≠ 0 := sub_ne_zero.2 hA₁
  have hD₂ : a₂ * B.1 + b₂ * B.2 - c₂ ≠ 0 := fun h ↦ hA₁ (by
    rw [← eq_of_lines_eq h₂₃ ((sub_eq_zero.1 h).trans hA₂.symm) (hB₃.trans hA₃.symm)]
    exact hB₁)
  have hD₃ : a₃ * C.1 + b₃ * C.2 - c₃ ≠ 0 := fun h ↦ hA₁ (by
    rw [← eq_of_lines_eq h₂₃ (hC₂.trans hA₂.symm) ((sub_eq_zero.1 h).trans hA₃.symm)]
    exact hC₁)
  -- 三角形の内部：各直線に関して，その直線上にない頂点と同じ側にある点全体
  set T := {X : ℝ × ℝ | 0 < (a₁ * X.1 + b₁ * X.2 - c₁) * (a₁ * A.1 + b₁ * A.2 - c₁) ∧
      0 < (a₂ * X.1 + b₂ * X.2 - c₂) * (a₂ * B.1 + b₂ * B.2 - c₂) ∧
      0 < (a₃ * X.1 + b₃ * X.2 - c₃) * (a₃ * C.1 + b₃ * C.2 - c₃)} with hT
  have hThull : T ⊆ convexHull ℝ {A, B, C} := fun X hX ↦
    mem_convexHull_of_three_lines h₂₃ hA₂ hA₃ hB₁ hB₃ hC₁ hC₂ hX
  have hinterior : interior (convexHull ℝ {A, B, C}) = T := by
    refine Set.Subset.antisymm (fun X hX ↦ ?_) (interior_maximal hThull ?_)
    · have hsub {a b c d : ℝ} (hA : 0 ≤ (a * A.1 + b * A.2 - c) * d)
          (hB : 0 ≤ (a * B.1 + b * B.2 - c) * d) (hC : 0 ≤ (a * C.1 + b * C.2 - c) * d) :
          X ∈ interior {Y : ℝ × ℝ | 0 ≤ (a * Y.1 + b * Y.2 - c) * d} :=
        interior_mono (convexHull_min (by simp [Set.insert_subset_iff, hA, hB, hC])
          (convex_halfPlane a b c d)) hX
      have hab {a b a' b' : ℝ} (h : a * b' ≠ a' * b) : a ≠ 0 ∨ b ≠ 0 := by
        by_contra! h'
        simp [h'.1, h'.2] at h
      refine ⟨pos_of_mem_interior_halfPlane (hab h₁₂) hD₁ (hsub ?_ ?_ ?_),
        pos_of_mem_interior_halfPlane (hab h₂₃) hD₂ (hsub ?_ ?_ ?_),
        pos_of_mem_interior_halfPlane (hab h₁₃.symm) hD₃ (hsub ?_ ?_ ?_)⟩ <;>
        simp only [hA₂, hA₃, hB₁, hB₃, hC₁, hC₂, sub_self, zero_mul, le_refl, mul_self_nonneg]
    · exact ((isOpen_lt continuous_const (by fun_prop)).and
        ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt continuous_const (by fun_prop))))
  rw [hinterior]
  ext p
  constructor
  · -- 三角形の外の点からは，ある頂点と反対の向きの半直線が S と交わらない
    rintro ⟨hp, hb⟩
    by_contra hpT
    by_cases h₁ : 0 < (a₁ * p.1 + b₁ * p.2 - c₁) * (a₁ * A.1 + b₁ * A.2 - c₁)
    · by_cases h₂ : 0 < (a₂ * p.1 + b₂ * p.2 - c₂) * (a₂ * B.1 + b₂ * B.2 - c₂)
      · by_cases h₃ : 0 < (a₃ * p.1 + b₃ * p.2 - c₃) * (a₃ * C.1 + b₃ * C.2 - c₃)
        · exact hpT ⟨h₁, h₂, h₃⟩
        · refine not_isBounded_of_three_lines hS hp (fun h ↦ hp (h ▸ ?_)) ?_ ?_ ?_ hb (V := C)
          · rw [hS]; exact Or.inl (Or.inl hC₁)
          · rw [hC₁, sub_self, zero_mul]
          · rw [hC₂, sub_self, zero_mul]
          · rw [mul_comm]; exact not_lt.1 h₃
      · refine not_isBounded_of_three_lines hS hp (fun h ↦ hp (h ▸ ?_)) ?_ ?_ ?_ hb (V := B)
        · rw [hS]; exact Or.inl (Or.inl hB₁)
        · rw [hB₁, sub_self, zero_mul]
        · rw [mul_comm]; exact not_lt.1 h₂
        · rw [hB₃, sub_self, zero_mul]
    · refine not_isBounded_of_three_lines hS hp (fun h ↦ hp (h ▸ hAS)) ?_ ?_ ?_ hb (V := A)
      · rw [mul_comm]; exact not_lt.1 h₁
      · rw [hA₂, sub_self, zero_mul]
      · rw [hA₃, sub_self, zero_mul]
  · -- 三角形の内部の点を含む連結成分は三角形の内部に含まれ，有界
    intro hpT
    refine ⟨notMem_of_three_lines hS hpT, ((Set.toFinite _).isCompact_convexHull ℝ).isBounded.subset
      ((connectedComponentIn_subset_of_three_lines hS hpT).trans hThull)⟩

/-- 3直線で囲まれた三角形の面積：どの2本も交わる3直線 aᵢx + bᵢy = cᵢ（i = 1, 2, 3）で囲まれた
部分（境界を含む）の面積は，3交点を頂点とする三角形の面積に等しい（3本が1点で交わるときは
どちらも 0）。
`enclosed_three_lines_eq_interior_convexHull` と，三角形の周の面積が 0 であることによる。 -/
theorem volume_closure_enclosed_three_lines {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ}
    (h₁₂ : a₁ * b₂ ≠ a₂ * b₁) (h₁₃ : a₁ * b₃ ≠ a₃ * b₁) (h₂₃ : a₂ * b₃ ≠ a₃ * b₂)
    {S : Set (ℝ × ℝ)}
    (hS : S = {X | a₁ * X.1 + b₁ * X.2 = c₁} ∪ {X | a₂ * X.1 + b₂ * X.2 = c₂} ∪
      {X | a₃ * X.1 + b₃ * X.2 = c₃})
    {A B C : ℝ × ℝ}
    (hA₂ : a₂ * A.1 + b₂ * A.2 = c₂) (hA₃ : a₃ * A.1 + b₃ * A.2 = c₃)
    (hB₁ : a₁ * B.1 + b₁ * B.2 = c₁) (hB₃ : a₃ * B.1 + b₃ * B.2 = c₃)
    (hC₁ : a₁ * C.1 + b₁ * C.2 = c₁) (hC₂ : a₂ * C.1 + b₂ * C.2 = c₂) :
    MeasureTheory.volume
        (closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)}) =
      MeasureTheory.volume (convexHull ℝ {A, B, C}) := by
  rw [enclosed_three_lines_eq_interior_convexHull h₁₂ h₁₃ h₂₃ hS hA₂ hA₃ hB₁ hB₃ hC₁ hC₂]
  refine le_antisymm (MeasureTheory.measure_mono (closure_minimal interior_subset
    ((Set.toFinite _).isCompact_convexHull ℝ).isClosed)) ?_
  rw [← measure_interior_of_null_frontier ((convex_convexHull ℝ _).addHaar_frontier _)]
  exact MeasureTheory.measure_mono subset_closure

section Hyperplane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 立体を平面で切り分けた部分：x₀ に関して星形（x₀ と K の各点を結ぶ線分が K に入る。凸なら
よい）の立体 K を超平面 φ(x) = d（φ は連続線形写像）で切ると，切り口を除いた K の x₀ を含む
連結成分は，K のうち φ(x) < d の部分（x₀ の側の開半空間との共通部分）。φ(x) < d の部分は
x₀ に関して星形なので連結で，φ(x) < d と φ(x) > d の2つの開集合で分かれる。 -/
theorem connectedComponentIn_diff_hyperplane {K : Set E} {x₀ : E} (hK : StarConvex ℝ x₀ K)
    (hx₀ : x₀ ∈ K) (φ : E →L[ℝ] ℝ) {d : ℝ} (hφ : φ x₀ < d) :
    connectedComponentIn (K \ {x | φ x = d}) x₀ = K ∩ {x | φ x < d} := by
  have hsub : K ∩ {x | φ x < d} ⊆ K \ {x | φ x = d} := fun x hx ↦ ⟨hx.1, hx.2.ne⟩
  refine Set.Subset.antisymm (fun x hx ↦ ⟨(connectedComponentIn_subset _ _ hx).1, ?_⟩)
    ((StarConvex.isPathConnected (hK.inter
      ((convex_halfSpace_lt φ.toLinearMap.isLinear d).starConvex hφ))
        ⟨hx₀, hφ⟩).isConnected.isPreconnected.subset_connectedComponentIn ⟨hx₀, hφ⟩ hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_lt φ.continuous continuous_const) (isOpen_lt continuous_const φ.continuous)
    (Set.disjoint_left.2 fun y (h₁ : φ y < d) (h₂ : d < φ y) ↦ lt_asymm h₁ h₂)
    (fun y hy ↦ Ne.lt_or_gt (connectedComponentIn_subset (K \ {x | φ x = d}) x₀ hy).2)
    ⟨x₀, mem_connectedComponentIn (hsub ⟨hx₀, hφ⟩), hφ⟩ hx

/-- 立体を平面で切り分けた部分（切り口を含む）：x₀ に関して星形（凸ならよい）な閉集合 K を超平面
φ(x) = d（φ は連続線形写像）で切ると，切り口を除いた K の x₀ を含む連結成分の閉包は，K と
閉半空間 φ(x) ≤ d の共通部分（「平面で切った2つの立体」の x₀ の側）。
`connectedComponentIn_diff_hyperplane` で求めた φ(x) < d の部分の閉包をとる。 -/
theorem closure_connectedComponentIn_diff_hyperplane {K : Set E} {x₀ : E}
    (hK : StarConvex ℝ x₀ K) (hKc : IsClosed K) (hx₀ : x₀ ∈ K) (φ : E →L[ℝ] ℝ) {d : ℝ}
    (hφ : φ x₀ < d) :
    closure (connectedComponentIn (K \ {x | φ x = d}) x₀) = K ∩ {x | φ x ≤ d} := by
  rw [connectedComponentIn_diff_hyperplane hK hx₀ φ hφ]
  refine Set.Subset.antisymm (closure_minimal
    (fun x (hx : x ∈ K ∩ {x | φ x < d}) ↦ ⟨hx.1, (show φ x < d from hx.2).le⟩)
    (hKc.inter (isClosed_le φ.continuous continuous_const))) fun x ⟨hx, hxd⟩ ↦ ?_
  -- x₀ から x へ向かう線分上の点 (1 - θ)x₀ + θx（0 < θ < 1）は K の φ(x) < d の部分にあり，
  -- θ → 1 で x に近づく
  refine mem_closure_of_tendsto (f := fun θ : ℝ ↦ (1 - θ) • x₀ + θ • x)
    (b := nhdsWithin 1 (Set.Iio 1)) ?_ ?_
  · have : Continuous fun θ : ℝ ↦ (1 - θ) • x₀ + θ • x := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    refine ⟨hK hx (by linarith [hθ.2]) hθ.1.le (by ring), ?_⟩
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    nlinarith [mul_lt_mul_of_pos_left hφ (sub_pos.2 hθ.2), mul_le_mul_of_nonneg_left hxd hθ.1.le]

/-- 立体を平面で切り分けた部分（切り口を含む）：`closure_connectedComponentIn_diff_hyperplane` で
x₀ が φ(x) > d の側にある場合。連結成分の閉包は K と閉半空間 φ(x) ≥ d の共通部分。 -/
theorem closure_connectedComponentIn_diff_hyperplane_of_lt {K : Set E} {x₀ : E}
    (hK : StarConvex ℝ x₀ K) (hKc : IsClosed K) (hx₀ : x₀ ∈ K) (φ : E →L[ℝ] ℝ) {d : ℝ}
    (hφ : d < φ x₀) :
    closure (connectedComponentIn (K \ {x | φ x = d}) x₀) = K ∩ {x | d ≤ φ x} := by
  have h := closure_connectedComponentIn_diff_hyperplane hK hKc hx₀ (-φ) (d := -d)
    (by simpa using hφ)
  simpa using h

end Hyperplane

end NyushiMath
