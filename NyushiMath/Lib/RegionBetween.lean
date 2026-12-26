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
- 2曲線の間を通って遠くへ行ける：点 p から右では常に u(x) < v(x) で，2曲線の間に S の点がなければ，
  p を含む Sᶜ の連結成分は有界でない（左へ，上へ，下へも）。
- 以上をまとめて，囲まれた部分 = 2曲線で挟まれた部分。
- 2つのグラフ y = u(x)，y = v(x) と縦の直線 x = a，x = b で囲まれた部分は，2つのグラフの間の a ≤ x ≤ b の
  縦線集合（直線全体が境界に入っていてもよく，a < x < b の外に別の境界があってもよい）。
- 2点で交わる（または接する）2つのグラフ y = u(x)，y = v(x) で囲まれた部分（放物線と直線で囲まれた
  部分など）は，2つのグラフの間の縦線集合。
- 2つの弧 y = u(x)，y = v(x)（a ≤ x ≤ b）と両端の縦の線分 x = a，x = b からなる閉曲線で囲まれた
  部分は，2つの弧の間の縦線集合（端点で2つの弧がつながるときは，線分が1点に縮む）。
- 楕円 (x - x₀)²/a² + (y - y₀)²/b² = 1 で囲まれた部分は，不等式
  (x - x₀)²/a² + (y - y₀)²/b² ≤ 1 の表す図形。
- 2曲線が区間の内側でも交わる（接する）とき，囲まれた部分は，上下を決めずに y が2曲線の間にある
  縦線集合（`Set.uIcc`）。部分ごとに扱うときは，内側の交点で区間を分けた縦線集合のそれぞれ。

平面 `EuclideanSpace ℝ (Fin 2)` で書いた囲まれた部分を `ℝ × ℝ` の定理で扱うために，囲まれた部分が
連続な線形同型（と平行移動の合成）で移ること（座標平面の囲まれた部分を `ℝ × ℝ` で考えてよいこと，
斜交座標で考えてよいこと）も置く。

囲まれた部分は境界を含めて（閉包 `closure` で）書くので，それが a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形に
一致することも置く。その図形の境界線（`frontier`。囲まれた図形の周の長さを求めるときに使う）が，2曲線の
弧と両端の縦の線分を合わせたもの（2曲線が両端で交わるなら，2曲線の弧だけ）であることも置く。

3直線で囲まれた三角形は `NyushiMath/Lib/EnclosedTriangle.lean`，立体を平面で切り分けた部分は
`NyushiMath/Lib/Volume.lean` に置く。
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

/-- a ≤ x ≤ b で連続な2曲線で挟まれた a < x < b の部分（境界を含まない）は有界。
`isBounded_between_of_continuousOn` の部分集合。 -/
theorem isBounded_regionBetween {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) :
    Bornology.IsBounded (regionBetween u v (Set.Ioo a b)) :=
  (isBounded_between_of_continuousOn hu hv).subset fun _ hp ↦
    ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩

/-- a < x < b で連続な2曲線 y = u(x)，y = v(x) で挟まれた a < x < b の部分（境界を含まない）は
開集合。 -/
theorem isOpen_regionBetween {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Ioo a b))
    (hv : ContinuousOn v (Set.Ioo a b)) : IsOpen (regionBetween u v (Set.Ioo a b)) := by
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - u p.1, v p.1 - p.2))
      (Prod.fst ⁻¹' Set.Ioo a b) :=
    (continuous_snd.continuousOn.sub (hu.comp continuous_fst.continuousOn fun _ hp ↦ hp)).prodMk
      ((hv.comp continuous_fst.continuousOn fun _ hp ↦ hp).sub continuous_snd.continuousOn)
  convert hf.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_fst)
    (isOpen_Ioi.prod isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))) using 1
  ext p
  simp [regionBetween]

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

/-- S 上の点を除いた集合で p を含む連結成分は，p を含む領域 R（a ≤ x ≤ b で連続な2曲線
y = u(x)，y = v(x) で挟まれた a < x < b の部分）に一致する。ただし R は S と交わらず，R に境界を
加えた部分のうち R に入らない点はすべて S 上にあるとする。`connectedComponentIn_eq_of_isOpen` で
U が2曲線で挟まれた部分の場合。 -/
theorem connectedComponentIn_eq_regionBetween {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    {p : ℝ × ℝ} (hp : p ∈ regionBetween u v (Set.Ioo a b)) :
    connectedComponentIn Sᶜ p = regionBetween u v (Set.Ioo a b) := by
  have hu' := hu.mono Set.Ioo_subset_Icc_self
  have hv' := hv.mono Set.Ioo_subset_Icc_self
  exact connectedComponentIn_eq_of_isOpen (isOpen_regionBetween hu' hv') (isClosed_between hu hv)
    (fun q hq ↦ ⟨Set.Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩) hRS
    (fun q ⟨hqS, hqK⟩ ↦ hKS q hqK.1 hqK.2 hqS)
    (isPreconnected_regionBetween_of_continuousOn hu' hv' huv) hp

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

/-- 動く線分の上を通って遠くへ行ける：両端 U(t)，V(t)（t ≥ 0）が連続に動く線分（両端を除く）が S と
交わらず，いくらでも遠くへ行くならば，t = 0 の線分上の点 p を含む Sᶜ の連結成分は有界でない（線分を p と
同じ比に分ける点をたどる）。2曲線の間を通って右・左・上・下へ行く形の一般形。 -/
theorem not_isBounded_connectedComponentIn_of_openSegment {S : Set (ℝ × ℝ)} {U V : ℝ → ℝ × ℝ}
    {p : ℝ × ℝ} (hU : ContinuousOn U (Set.Ici 0)) (hV : ContinuousOn V (Set.Ici 0))
    (hp : p ∈ openSegment ℝ (U 0) (V 0))
    (hS : ∀ t, 0 ≤ t → ∀ q ∈ openSegment ℝ (U t) (V t), q ∉ S)
    (hunb : ∀ C, ∃ t, 0 ≤ t ∧ ∀ q ∈ openSegment ℝ (U t) (V t), C < |q.1| ∨ C < |q.2|) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have hm : ∀ t : ℝ, max t 0 ∈ Set.Ici (0 : ℝ) := fun t ↦ Set.mem_Ici.2 (le_max_right _ _)
  have hc : Continuous fun t : ℝ ↦ max t 0 := by fun_prop
  have hmem (t : ℝ) : a • U t + b • V t ∈ openSegment ℝ (U t) (V t) := ⟨a, b, ha, hb, hab, rfl⟩
  refine not_isBounded_connectedComponentIn_of_path
    (fun t ↦ a • U (max t 0) + b • V (max t 0))
    (((hU.comp_continuous hc hm).const_smul a).add ((hV.comp_continuous hc hm).const_smul b))
    (by simp) (fun t _ ↦ hS _ (hm t) _ (hmem _)) fun C ↦ ?_
  obtain ⟨t, ht, h⟩ := hunb C
  exact ⟨t, ht, by simpa only [max_eq_left ht] using h _ (hmem t)⟩

/-- 縦の線分（両端を除く）上の点：(x, c) と (x, d)（c < d）を結ぶ線分の点は，x 座標が x で，y 座標が
c と d の間の点。 -/
theorem mem_openSegment_vertical {x c d : ℝ} (h : c < d) {q : ℝ × ℝ} :
    q ∈ openSegment ℝ (x, c) (x, d) ↔ q.1 = x ∧ c < q.2 ∧ q.2 < d := by
  rw [← Prod.image_mk_openSegment_right, openSegment_eq_Ioo h]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨q.2, hy, rfl⟩

/-- 横の線分（両端を除く）上の点：(c, y) と (d, y)（c < d）を結ぶ線分の点は，y 座標が y で，x 座標が
c と d の間の点。 -/
theorem mem_openSegment_horizontal {y c d : ℝ} (h : c < d) {q : ℝ × ℝ} :
    q ∈ openSegment ℝ (c, y) (d, y) ↔ q.2 = y ∧ c < q.1 ∧ q.1 < d := by
  rw [← Prod.image_mk_openSegment_left, openSegment_eq_Ioo h]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, hx⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨q.1, hx, rfl⟩

/-- 2曲線の間を通って右へ遠くへ行ける：点 p が2曲線 y = u(x)，y = v(x) の間にあり，p から右で u，v が
連続かつ u(x) < v(x) で，2曲線の間に S の点がなければ，p を含む Sᶜ の連結成分は有界でない。S に2曲線の
ほかの境界（座標軸など）があってもよい。`not_isBounded_connectedComponentIn_of_openSegment` で縦の線分を
右へ動かす場合。 -/
theorem not_isBounded_connectedComponentIn_of_between_right {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {p : ℝ × ℝ} (hu : ContinuousOn u (Set.Ici p.1)) (hv : ContinuousOn v (Set.Ici p.1))
    (huv : ∀ x, p.1 ≤ x → u x < v x) (h₁ : u p.1 < p.2) (h₂ : p.2 < v p.1)
    (hS : ∀ q ∈ S, p.1 ≤ q.1 → ¬ (u q.1 < q.2 ∧ q.2 < v q.1)) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  have hm : Set.MapsTo (fun t : ℝ ↦ p.1 + t) (Set.Ici 0) (Set.Ici p.1) := fun t ht ↦
    Set.mem_Ici.2 (le_add_of_nonneg_right ht)
  have hc : ContinuousOn (fun t : ℝ ↦ p.1 + t) (Set.Ici 0) := by fun_prop
  have hseg {t : ℝ} (ht : 0 ≤ t) (q : ℝ × ℝ) :=
    mem_openSegment_vertical (q := q) (x := p.1 + t) (huv _ (hm ht))
  refine not_isBounded_connectedComponentIn_of_openSegment
    (U := fun t ↦ (p.1 + t, u (p.1 + t))) (V := fun t ↦ (p.1 + t, v (p.1 + t)))
    (hc.prodMk (hu.comp hc hm)) (hc.prodMk (hv.comp hc hm))
    ((hseg le_rfl p).2 (by simp [h₁, h₂])) (fun t ht q hq hqS ↦ ?_)
    fun C ↦ ⟨|C| + |p.1| + 1, by positivity, fun q hq ↦ Or.inl ?_⟩
  · obtain ⟨h, h'⟩ := (hseg ht q).1 hq
    exact hS q hqS (h ▸ hm ht) (h ▸ h')
  · rw [((hseg (by positivity) q).1 hq).1]
    linarith [le_abs_self C, neg_abs_le p.1, le_abs_self (p.1 + (|C| + |p.1| + 1))]

/-- 2曲線の間を通って左へ遠くへ行ける。`not_isBounded_connectedComponentIn_of_between_right` で左右を逆に
したもの。 -/
theorem not_isBounded_connectedComponentIn_of_between_left {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {p : ℝ × ℝ} (hu : ContinuousOn u (Set.Iic p.1)) (hv : ContinuousOn v (Set.Iic p.1))
    (huv : ∀ x, x ≤ p.1 → u x < v x) (h₁ : u p.1 < p.2) (h₂ : p.2 < v p.1)
    (hS : ∀ q ∈ S, q.1 ≤ p.1 → ¬ (u q.1 < q.2 ∧ q.2 < v q.1)) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  have hm : Set.MapsTo (fun t : ℝ ↦ p.1 - t) (Set.Ici 0) (Set.Iic p.1) := fun t ht ↦
    Set.mem_Iic.2 (sub_le_self _ ht)
  have hc : ContinuousOn (fun t : ℝ ↦ p.1 - t) (Set.Ici 0) := by fun_prop
  have hseg {t : ℝ} (ht : 0 ≤ t) (q : ℝ × ℝ) :=
    mem_openSegment_vertical (q := q) (x := p.1 - t) (huv _ (hm ht))
  refine not_isBounded_connectedComponentIn_of_openSegment
    (U := fun t ↦ (p.1 - t, u (p.1 - t))) (V := fun t ↦ (p.1 - t, v (p.1 - t)))
    (hc.prodMk (hu.comp hc hm)) (hc.prodMk (hv.comp hc hm))
    ((hseg le_rfl p).2 (by simp [h₁, h₂])) (fun t ht q hq hqS ↦ ?_)
    fun C ↦ ⟨|C| + |p.1| + 1, by positivity, fun q hq ↦ Or.inl ?_⟩
  · obtain ⟨h, h'⟩ := (hseg ht q).1 hq
    exact hS q hqS (h ▸ hm ht) (h ▸ h')
  · rw [((hseg (by positivity) q).1 hq).1]
    linarith [le_abs_self C, le_abs_self p.1, neg_abs_le (p.1 - (|C| + |p.1| + 1))]

/-- 2曲線の間を通って上へ遠くへ行ける：2曲線 x = u(y)，x = v(y) の間を通る。
`not_isBounded_connectedComponentIn_of_between_right` で x と y を入れ替えたもの。 -/
theorem not_isBounded_connectedComponentIn_of_between_above {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {p : ℝ × ℝ} (hu : ContinuousOn u (Set.Ici p.2)) (hv : ContinuousOn v (Set.Ici p.2))
    (huv : ∀ y, p.2 ≤ y → u y < v y) (h₁ : u p.2 < p.1) (h₂ : p.1 < v p.2)
    (hS : ∀ q ∈ S, p.2 ≤ q.2 → ¬ (u q.2 < q.1 ∧ q.1 < v q.2)) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  have hm : Set.MapsTo (fun t : ℝ ↦ p.2 + t) (Set.Ici 0) (Set.Ici p.2) := fun t ht ↦
    Set.mem_Ici.2 (le_add_of_nonneg_right ht)
  have hc : ContinuousOn (fun t : ℝ ↦ p.2 + t) (Set.Ici 0) := by fun_prop
  have hseg {t : ℝ} (ht : 0 ≤ t) (q : ℝ × ℝ) :=
    mem_openSegment_horizontal (q := q) (y := p.2 + t) (huv _ (hm ht))
  refine not_isBounded_connectedComponentIn_of_openSegment
    (U := fun t ↦ (u (p.2 + t), p.2 + t)) (V := fun t ↦ (v (p.2 + t), p.2 + t))
    ((hu.comp hc hm).prodMk hc) ((hv.comp hc hm).prodMk hc)
    ((hseg le_rfl p).2 (by simp [h₁, h₂])) (fun t ht q hq hqS ↦ ?_)
    fun C ↦ ⟨|C| + |p.2| + 1, by positivity, fun q hq ↦ Or.inr ?_⟩
  · obtain ⟨h, h'⟩ := (hseg ht q).1 hq
    exact hS q hqS (h ▸ hm ht) (h ▸ h')
  · rw [((hseg (by positivity) q).1 hq).1]
    linarith [le_abs_self C, neg_abs_le p.2, le_abs_self (p.2 + (|C| + |p.2| + 1))]

/-- 2曲線の間を通って下へ遠くへ行ける。`not_isBounded_connectedComponentIn_of_between_above` で上下を逆に
したもの。 -/
theorem not_isBounded_connectedComponentIn_of_between_below {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {p : ℝ × ℝ} (hu : ContinuousOn u (Set.Iic p.2)) (hv : ContinuousOn v (Set.Iic p.2))
    (huv : ∀ y, y ≤ p.2 → u y < v y) (h₁ : u p.2 < p.1) (h₂ : p.1 < v p.2)
    (hS : ∀ q ∈ S, q.2 ≤ p.2 → ¬ (u q.2 < q.1 ∧ q.1 < v q.2)) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  have hm : Set.MapsTo (fun t : ℝ ↦ p.2 - t) (Set.Ici 0) (Set.Iic p.2) := fun t ht ↦
    Set.mem_Iic.2 (sub_le_self _ ht)
  have hc : ContinuousOn (fun t : ℝ ↦ p.2 - t) (Set.Ici 0) := by fun_prop
  have hseg {t : ℝ} (ht : 0 ≤ t) (q : ℝ × ℝ) :=
    mem_openSegment_horizontal (q := q) (y := p.2 - t) (huv _ (hm ht))
  refine not_isBounded_connectedComponentIn_of_openSegment
    (U := fun t ↦ (u (p.2 - t), p.2 - t)) (V := fun t ↦ (v (p.2 - t), p.2 - t))
    ((hu.comp hc hm).prodMk hc) ((hv.comp hc hm).prodMk hc)
    ((hseg le_rfl p).2 (by simp [h₁, h₂])) (fun t ht q hq hqS ↦ ?_)
    fun C ↦ ⟨|C| + |p.2| + 1, by positivity, fun q hq ↦ Or.inr ?_⟩
  · obtain ⟨h, h'⟩ := (hseg ht q).1 hq
    exact hS q hqS (h ▸ hm ht) (h ▸ h')
  · rw [((hseg (by positivity) q).1 hq).1]
    linarith [le_abs_self C, le_abs_self p.2, neg_abs_le (p.2 - (|C| + |p.2| + 1))]

/-- 2曲線で挟まれた領域（囲まれた部分の特定）：S 上にない点のうち，S を横切らずに行ける範囲
（Sᶜ の連結成分）が有界であるもの全体は，a ≤ x ≤ b で連続な2曲線 y = u(x)，y = v(x) で挟まれた
a < x < b，u(x) < y < v(x) の部分 R に一致する。ただし R は S と交わらず，R に境界を加えた部分のうち
R に入らない点はすべて S 上にあり，R の外の S 上にない点を含む連結成分は有界でないとする。2曲線が
区間の一部で重なり，R がいくつかの部分に分かれてもよい。 -/
theorem enclosed_eq_regionBetween {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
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
    exact (isBounded_regionBetween hu hv).subset <| connectedComponentIn_subset_of_isOpen
      (isOpen_regionBetween (hu.mono Set.Ioo_subset_Icc_self) (hv.mono Set.Ioo_subset_Icc_self))
      (isClosed_between hu hv)
      (fun q hq ↦ ⟨Set.Ioo_subset_Icc_self hq.1, Set.Ioo_subset_Icc_self hq.2⟩)
      (fun q hq ↦ hKS q hq.2.1 hq.2.2 hq.1) hp

/-! ### 境界を含めた囲まれた部分 -/

/-- 2曲線で挟まれた部分に境界を含めたもの：a < b で，a ≤ x ≤ b で連続な2曲線 y = u(x)，y = v(x)
（a < x < b で u < v）で挟まれた a < x < b の部分の閉包は，a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形。 -/
theorem closure_regionBetween {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x) :
    closure (regionBetween u v (Set.Ioo a b)) =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  apply Set.Subset.antisymm
  · exact closure_minimal
      (fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩)
      (isClosed_between hu hv)
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    -- y = (1 - t)u(x) + tv(x)（0 ≤ t ≤ 1）と表し，(x, t) を a < x < b，0 < t < 1 の点で近づける
    dsimp only at hx hy
    rw [← segment_eq_Icc (hy.1.trans hy.2), segment_eq_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    have hcl : closure (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1) = Set.Icc a b ×ˢ Set.Icc 0 1 := by
      rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo zero_ne_one]
    have hfst : Set.MapsTo Prod.fst (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) (Set.Icc a b) :=
      fun _ hq ↦ hq.1
    have hφ : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, (1 - q.2) • u q.1 + q.2 • v q.1))
        (closure (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1)) := by
      rw [hcl]
      exact continuousOn_fst.prodMk (((continuousOn_const.sub continuousOn_snd).smul
        (hu.comp continuousOn_fst hfst)).add
          (continuousOn_snd.smul (hv.comp continuousOn_fst hfst)))
    have hxt : (x, t) ∈ closure (Set.Ioo a b ×ˢ Set.Ioo (0 : ℝ) 1) := by
      rw [hcl]
      exact ⟨hx, ht⟩
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ (q.1, (1 - q.2) • u q.1 + q.2 • v q.1))
        (Set.Ioo a b ×ˢ Set.Ioo 0 1) (regionBetween u v (Set.Ioo a b)) := by
      rintro ⟨x, t⟩ ⟨hx, ht₀, ht₁⟩
      have h := huv x hx
      dsimp only at ht₀ ht₁
      refine ⟨hx, ?_, ?_⟩ <;> simp only [smul_eq_mul] <;> nlinarith
    exact closure_mono (Set.image_subset_iff.2 hmaps) (hφ.image_closure ⟨_, hxt, rfl⟩)

/-- 2曲線で挟まれた図形の境界線：u，v が a ≤ x ≤ b で連続のとき，a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す
図形の境界は，そのうち2直線 x = a，x = b と2曲線 y = u(x)，y = v(x) の上にある部分。 -/
theorem frontier_between {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b)) :
    frontier {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1) ∧
        (p.1 = a ∨ p.1 = b ∨ p.2 = u p.1 ∨ p.2 = v p.1)} := by
  set K := {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} with hK
  rw [(isClosed_between hu hv).frontier_eq]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨hx, hy⟩, hi⟩
    refine ⟨hx, hy, ?_⟩
    by_contra! h
    -- どの直線・曲線の上にもない点は，開集合である内側の部分に含まれる
    exact hi (interior_maximal (s := K) (t := regionBetween u v (Set.Ioo a b))
      (fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩)
      (isOpen_regionBetween (hu.mono Set.Ioo_subset_Icc_self)
        (hv.mono Set.Ioo_subset_Icc_self))
      ⟨⟨lt_of_le_of_ne hx.1 h.1.symm, lt_of_le_of_ne hx.2 h.2.1⟩,
        lt_of_le_of_ne hy.1 h.2.2.1.symm, lt_of_le_of_ne hy.2 h.2.2.2⟩)
  · rintro ⟨hx, hy, h⟩
    refine ⟨⟨hx, hy⟩, fun hi ↦ ?_⟩
    -- 内点なら，どの向き (c, d) にも少し動ける
    have hmove (c d : ℝ) : ∃ ε > 0, (x + ε * c, y + ε * d) ∈ K := by
      have hn : (fun t : ℝ ↦ (x + t * c, y + t * d)) ⁻¹' K ∈ nhds 0 :=
        (by fun_prop : Continuous fun t : ℝ ↦ (x + t * c, y + t * d)).continuousAt.preimage_mem_nhds
          (by simp only [zero_mul, add_zero]; exact mem_interior_iff_mem_nhds.1 hi)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hn
      exact ⟨ε / 2, half_pos hε, hball (by simp [abs_of_pos hε, hε])⟩
    dsimp only at h
    rcases h with h | h | h | h
    · obtain ⟨ε, hε, h'⟩ := hmove (-1) 0
      linarith [h'.1.1]
    · obtain ⟨ε, hε, h'⟩ := hmove 1 0
      linarith [h'.1.2]
    · obtain ⟨ε, hε, h'⟩ := hmove 0 (-1)
      have h₁ := h'.2.1
      simp only [mul_zero, add_zero] at h₁
      linarith
    · obtain ⟨ε, hε, h'⟩ := hmove 0 1
      have h₁ := h'.2.2
      simp only [mul_zero, add_zero] at h₁
      linarith

/-- 2曲線で囲まれた図形の境界線は，2曲線の弧を合わせたもの：u，v が a ≤ x ≤ b で連続，a < x < b で
u(x) ≤ v(x)，x = a，b で u(x) = v(x) のとき，a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形の境界は，
a ≤ x ≤ b の範囲の2曲線。`frontier_between` で2曲線が両端で交わる（2直線 x = a，x = b 上の部分が
1点に縮む）場合。 -/
theorem frontier_between_of_eq {u v : ℝ → ℝ} {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b)) (huv : ∀ x ∈ Set.Ioo a b, u x ≤ v x)
    (ha : u a = v a) (hb : u b = v b) :
    frontier {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} =
      {p | p.1 ∈ Set.Icc a b ∧ (p.2 = u p.1 ∨ p.2 = v p.1)} := by
  have hle : ∀ x ∈ Set.Icc a b, u x ≤ v x := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | h₁
    · exact ha.le
    rcases hx.2.eq_or_lt with rfl | h₂
    · exact hb.le
    exact huv x ⟨h₁, h₂⟩
  rw [frontier_between hu hv]
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hy, h | h | h⟩
    · dsimp only at h hy
      subst h
      exact ⟨hx, Or.inl (le_antisymm (hy.2.trans_eq ha.symm) hy.1)⟩
    · dsimp only at h hy
      subst h
      exact ⟨hx, Or.inl (le_antisymm (hy.2.trans_eq hb.symm) hy.1)⟩
    · exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_, Or.inr (Or.inr h)⟩
    rcases h with h | h
    · exact ⟨h.ge, h.trans_le (hle x hx)⟩
    · exact ⟨(hle x hx).trans_eq h.symm, h.le⟩

/-- 2曲線で囲まれた図形（境界を含む）：u，v が a ≤ x ≤ b で連続のとき，S で囲まれた部分（S 上にない
点のうち，S を横切らずに行ける範囲（Sᶜ の連結成分）が有界であるもの全体）に境界を含めたものは，
a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形に一致する。仮定は，a < b と，a < x < b で u(x) < v(x) である
ことのほかは `enclosed_eq_regionBetween` と同じ。 -/
theorem closure_enclosed_eq_between {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    (hout : ∀ p, p ∉ S → p ∉ regionBetween u v (Set.Ioo a b) →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  rw [enclosed_eq_regionBetween hu hv hRS hKS hout, closure_regionBetween hu hv hab huv]

/-! ### 2つのグラフで囲まれた部分 -/

/-- 2つのグラフと縦の直線 x = a，x = b で囲まれた図形（境界を含む）：u，v は a ≤ x ≤ b で連続，
a < x < b で u(x) < v(x) とする。S の a < x < b の部分が2つのグラフ y = u(x)，y = v(x) の弧で，S が x = a，
x = b の線分 u(x) ≤ y ≤ v(x) を含むとき，S で囲まれた部分（境界を含む）は a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の
表す図形に一致する。ただし，a < x < b の範囲にない S 上にない点を含む Sᶜ の連結成分は有界でないとする。
S は直線 x = a，x = b の全体を含んでいてもよく，a < x < b の外に別の境界があってもよい。
`closure_enclosed_eq_between` の仮定のうち，a < x < b の点についてのものを示したもの。 -/
theorem closure_enclosed_eq_between_of_graphs_lines {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b)) (hab : a < b)
    (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hS : ∀ q ∈ S, q.1 ∈ Set.Ioo a b → q.2 = u q.1 ∨ q.2 = v q.1)
    (hSu : ∀ x ∈ Set.Ioo a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Ioo a b, (x, v x) ∈ S)
    (hSab : ∀ q : ℝ × ℝ, (q.1 = a ∨ q.1 = b) → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ S)
    (hout : ∀ p, p ∉ S → p.1 ∉ Set.Ioo a b → ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  have hR {x y : ℝ} (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Icc (u x) (v x)) (hq : (x, y) ∉ S) :
      (x, y) ∈ regionBetween u v (Set.Ioo a b) :=
    ⟨hx, lt_of_le_of_ne hy.1 fun h : u x = y ↦ hq (h ▸ hSu x hx),
      lt_of_le_of_ne hy.2 fun h : y = v x ↦ hq (h ▸ hSv x hx)⟩
  refine closure_enclosed_eq_between hu hv hab huv ?_ (fun q hx hy hq ↦ ?_) ?_
  · rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ hq
    rcases hS _ hq hx with h | h
    · exact h₁.ne' h
    · exact h₂.ne h
  · exact hR ⟨lt_of_le_of_ne hx.1 fun h ↦ hq (hSab _ (Or.inl h.symm) hy),
      lt_of_le_of_ne hx.2 fun h ↦ hq (hSab _ (Or.inr h) hy)⟩ hy hq
  · rintro ⟨x, y⟩ hq hnR
    by_cases hx : x ∈ Set.Ioo a b
    · have hSx {q : ℝ × ℝ} (hq' : q ∈ S) (hqx : q.1 = x) : q.2 = u x ∨ q.2 = v x :=
        hqx ▸ hS q hq' (hqx ▸ hx)
      rcases lt_or_ge (v x) y with hy | hy
      · refine not_isBounded_connectedComponentIn_of_above fun q hq' hqx ↦ ?_
        rcases hSx hq' hqx with h | h <;> rw [h]
        exacts [(huv x hx).trans hy, hy]
      rcases lt_or_ge y (u x) with hy' | hy'
      · refine not_isBounded_connectedComponentIn_of_below fun q hq' hqx ↦ ?_
        rcases hSx hq' hqx with h | h <;> rw [h]
        exacts [hy', hy'.trans (huv x hx)]
      exact absurd (hR hx ⟨hy', hy⟩ hq) hnR
    · exact hout _ hq hx

/-- 2つのグラフと縦の線分で囲まれた図形（境界を含む）：S が2つのグラフ y = u(x)，y = v(x)（u，v は
a ≤ x ≤ b で連続）と縦の線分 x = a，x = b（u(x) ≤ y ≤ v(x)）の上にあり，a ≤ x ≤ b の部分の2つの弧と
2つの線分を含み，a < x < b で u(x) < v(x)，u(a) ≤ v(a)，u(b) ≤ v(b) のとき，S で囲まれた部分（境界を
含む）は a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形に一致する。ただし，x < a または x > b にある S 上に
ない点を含む Sᶜ の連結成分は有界でないとする。`closure_enclosed_eq_between_of_graphs_lines` で，S が
縦の線分だけを含む場合。 -/
theorem closure_enclosed_eq_between_of_graphs_segments {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x) (ha : u a ≤ v a) (hb : u b ≤ v b)
    (hS : ∀ q ∈ S, q.2 = u q.1 ∨ q.2 = v q.1 ∨
      ((q.1 = a ∨ q.1 = b) ∧ q.2 ∈ Set.Icc (u q.1) (v q.1)))
    (hSu : ∀ x ∈ Set.Icc a b, (x, u x) ∈ S) (hSv : ∀ x ∈ Set.Icc a b, (x, v x) ∈ S)
    (hSab : ∀ q : ℝ × ℝ, (q.1 = a ∨ q.1 = b) → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ S)
    (hout : ∀ p, p ∉ S → p.1 ∉ Set.Icc a b →
      ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p)) :
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (u p.1) (v p.1)} := by
  refine closure_enclosed_eq_between_of_graphs_lines hu hv hab huv (fun q hq hx ↦ ?_)
    (fun x hx ↦ hSu x (Set.Ioo_subset_Icc_self hx)) (fun x hx ↦ hSv x (Set.Ioo_subset_Icc_self hx))
    hSab fun p hp hx ↦ ?_
  · rcases hS q hq with h | h | ⟨h | h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hx.1.ne'
    · exact absurd h hx.2.ne
  · by_cases hx' : p.1 ∈ Set.Icc a b
    swap
    · exact hout p hp hx'
    -- x = a，b では，線分の外にある点から上または下へ遠くへ行ける
    have hx₀ : p.1 = a ∨ p.1 = b := by
      by_contra! h
      exact hx ⟨hx'.1.lt_of_ne' h.1, hx'.2.lt_of_ne h.2⟩
    have hle : u p.1 ≤ v p.1 := by rcases hx₀ with h | h <;> rw [h] <;> assumption
    have hSK {q : ℝ × ℝ} (hq : q ∈ S) (hqx : q.1 = p.1) : q.2 ∈ Set.Icc (u p.1) (v p.1) := by
      rw [← hqx] at hle ⊢
      rcases hS q hq with h | h | ⟨-, h⟩
      exacts [⟨h.ge, h.trans_le hle⟩, ⟨hle.trans_eq h.symm, h.le⟩, h]
    rcases lt_or_ge (v p.1) p.2 with hy | hy
    · exact not_isBounded_connectedComponentIn_of_above fun q hq hqx ↦ (hSK hq hqx).2.trans_lt hy
    rcases lt_or_ge p.2 (u p.1) with hy' | hy'
    · exact not_isBounded_connectedComponentIn_of_below fun q hq hqx ↦ hy'.trans_le (hSK hq hqx).1
    exact absurd (hSab p hx₀ ⟨hy', hy⟩) hp

/-- 2つのグラフで囲まれた図形（境界を含む）：S が2つのグラフ y = u(x)，y = v(x)（u，v は a ≤ x ≤ b で
連続）の上にあり，a ≤ x ≤ b の部分の2つの弧を含み，a < x < b で u(x) < v(x)，x = a，b で
u(x) = v(x) のとき，S で囲まれた部分（境界を含む）は a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形に一致する。
ただし，x < a または x > b にある S 上にない点を含む Sᶜ の連結成分は有界でないとする。
`closure_enclosed_eq_between_of_graphs_segments` で両端の線分が1点に縮む場合。 -/
theorem closure_enclosed_eq_between_of_graphs {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x) (ha : u a = v a) (hb : u b = v b)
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
  closure_enclosed_eq_between_of_graphs hu.continuousOn hv.continuousOn hab huv ha hb
    (fun q hq ↦ (hS q).1 hq) (fun _ _ ↦ (hS _).2 (Or.inl rfl)) (fun _ _ ↦ (hS _).2 (Or.inr rfl))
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

/-- 2つのグラフと両端の縦の線分で囲まれた部分：u，v が a ≤ x ≤ b で連続で，a < b，a < x < b で
u(x) < v(x)，u(a) ≤ v(a)，u(b) ≤ v(b) のとき，2つの弧 y = u(x)，y = v(x)（a ≤ x ≤ b）と縦の線分
x = a（u(a) ≤ y ≤ v(a)），x = b（u(b) ≤ y ≤ v(b)）からなる閉曲線 S で囲まれた部分（境界を含む）は
a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形（u(a) = v(a) なら x = a の線分は1点に縮む）。曲線と縦の線分で
囲まれた図形の面積を出すときに答案で暗黙に使う。 -/
theorem closure_enclosed_arcs_segments {u v : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hab : a < b) (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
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

/-- 閉曲線で囲まれた部分：u，v が a ≤ x ≤ b で連続で，a < x < b で u(x) < v(x)，x = a，b で
u(x) = v(x) のとき，2つの弧 y = u(x)，y = v(x)（a ≤ x ≤ b）からなる閉曲線 S で囲まれた部分（境界を
含む）は a ≤ x ≤ b，u(x) ≤ y ≤ v(x) の表す図形。楕円や媒介変数表示の閉曲線を上側・下側のグラフに
分けて面積を出すときに答案で暗黙に使う。`closure_enclosed_arcs_segments` で両端の線分が1点に縮む
場合。 -/
theorem closure_enclosed_arcs {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    {a b : ℝ} (hu : ContinuousOn u (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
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

/-- 楕円で囲まれた部分：a, b > 0 のとき，楕円 (x - x₀)²/a² + (y - y₀)²/b² = 1 で囲まれた部分（境界を
含む）は，不等式 (x - x₀)²/a² + (y - y₀)²/b² ≤ 1 の表す図形。`closure_enclosed_arcs` で，2つの弧が
楕円の下半分・上半分 y = y₀ ∓ b√(1 - (x - x₀)²/a²) の場合。 -/
theorem closure_enclosed_ellipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ y₀ : ℝ) :
    let S : Set (ℝ × ℝ) := {p | (p.1 - x₀) ^ 2 / a ^ 2 + (p.2 - y₀) ^ 2 / b ^ 2 = 1}
    closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      {p | (p.1 - x₀) ^ 2 / a ^ 2 + (p.2 - y₀) ^ 2 / b ^ 2 ≤ 1} := by
  intro S
  set w : ℝ → ℝ := fun x ↦ b * √(1 - (x - x₀) ^ 2 / a ^ 2) with hw
  have hwc : Continuous w := by fun_prop
  -- 楕円上（内部）の点では (x - x₀)²/a² ≤ 1，すなわち x₀ - a ≤ x ≤ x₀ + a。
  have hx (x : ℝ) : x ∈ Set.Icc (x₀ - a) (x₀ + a) ↔ 0 ≤ 1 - (x - x₀) ^ 2 / a ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity), sq_le_sq, abs_of_pos ha, abs_le, Set.mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hw₀ (x : ℝ) : 0 ≤ w x := by positivity
  have hw2 {x : ℝ} (h : x ∈ Set.Icc (x₀ - a) (x₀ + a)) :
      w x ^ 2 = b ^ 2 * (1 - (x - x₀) ^ 2 / a ^ 2) := by
    rw [hw, mul_pow, Real.sq_sqrt ((hx x).1 h)]
  have hend {x : ℝ} (h : (x - x₀) ^ 2 = a ^ 2) : w x = 0 := by
    rw [hw]
    simp only
    rw [h, div_self (by positivity), sub_self, Real.sqrt_zero, mul_zero]
  have key := closure_enclosed_arcs (S := S) (u := fun x ↦ y₀ - w x) (v := fun x ↦ y₀ + w x)
    (a := x₀ - a) (b := x₀ + a) (by fun_prop) (by fun_prop) ?_ (by linarith) ?_
    (by simp only [hend (show (x₀ - a - x₀) ^ 2 = a ^ 2 by ring)]; ring)
    (by simp only [hend (show (x₀ + a - x₀) ^ 2 = a ^ 2 by ring)]; ring)
  · rw [key]
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, h₁, h₂⟩
      have : (y - y₀) ^ 2 ≤ w x ^ 2 := sq_le_sq' (by linarith) (by linarith)
      rw [hw2 h] at this
      have := (div_le_iff₀' (by positivity)).2 this
      linarith
    · intro h
      have hy : 0 ≤ (y - y₀) ^ 2 / b ^ 2 := by positivity
      have hx' := (hx x).2 (by linarith)
      have : (y - y₀) ^ 2 ≤ w x ^ 2 := by
        rw [hw2 hx', ← div_le_iff₀' (by positivity)]
        linarith
      have := abs_le.1 (abs_le_of_sq_le_sq this (hw₀ x))
      exact ⟨hx', by linarith, by linarith⟩
  · rintro ⟨x, y⟩
    simp only [S, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hy : 0 ≤ (y - y₀) ^ 2 / b ^ 2 := by positivity
      have hx' := (hx x).2 (by linarith)
      have : (y - y₀) ^ 2 = w x ^ 2 := by
        rw [hw2 hx', mul_comm, ← div_eq_iff (by positivity)]
        linarith
      refine ⟨hx', (sq_eq_sq_iff_eq_or_eq_neg.1 this).symm.imp ?_ ?_⟩ <;> intro h <;> linarith
    · rintro ⟨h, hy⟩
      have : (y - y₀) ^ 2 = w x ^ 2 := by rcases hy with rfl | rfl <;> ring
      rw [this, hw2 h, mul_div_cancel_left₀ _ (by positivity)]
      ring
  · intro x h
    have : 0 < 1 - (x - x₀) ^ 2 / a ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]
      exact sq_lt_sq' (by linarith [h.1]) (by linarith [h.2])
    have : 0 < w x := by positivity
    linarith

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
private theorem between_uIoo_subset_compl {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
    (hS : ∀ q ∈ S, q.1 ∈ Set.Icc a b → q.2 = u q.1 ∨ q.2 = v q.1) :
    {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.uIoo (u p.1) (v p.1)} ⊆ Sᶜ := by
  rintro q ⟨hx, hy⟩ hq
  rcases hS q hq (Set.Ioo_subset_Icc_self hx) with h | h <;> rw [h] at hy
  · exact Set.left_notMem_uIoo hy
  · exact Set.right_notMem_uIoo hy

/-- S が a ≤ x ≤ b の範囲の2つの弧 y = u(x)，y = v(x) を含み，x = a，b で u(x) = v(x) のとき，
a ≤ x ≤ b で y が u(x) と v(x) の間（境界を含む）にある点のうち S 上にないものは，a < x < b で
y が u(x) と v(x) の間（境界を除く）にある。 -/
private theorem compl_inter_between_uIcc_subset {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {a b : ℝ}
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

/-- 囲まれた部分は，距離を定数倍以内に保つ同相写像で移る：同相写像 e : E → F が Lipschitz 連続で，
逆向きにも距離を定数倍以内に保つ（有界な集合と有界な集合が対応する）とき，e による，B で囲まれた
部分（B 上にない点のうち，Bᶜ の連結成分が有界なもの全体の閉包）の逆像は，e⁻¹(B) で囲まれた部分。 -/
theorem preimage_closure_enclosed_of_lipschitzWith {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (e : E ≃ₜ F) {K K' : NNReal} (hK : LipschitzWith K e)
    (hK' : AntilipschitzWith K' e) (B : Set F) :
    e ⁻¹' closure {P | P ∉ B ∧ Bornology.IsBounded (connectedComponentIn Bᶜ P)} =
      closure {p | p ∉ e ⁻¹' B ∧ Bornology.IsBounded (connectedComponentIn (e ⁻¹' B)ᶜ p)} := by
  rw [e.preimage_closure]
  congr 1
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine and_congr_right fun hp ↦ ?_
  have h : connectedComponentIn Bᶜ (e p) = e '' connectedComponentIn (e ⁻¹' B)ᶜ p := by
    have := e.image_connectedComponentIn (s := (e ⁻¹' B)ᶜ) hp
    rw [← Set.preimage_compl] at this
    rw [Set.image_preimage_eq _ e.surjective] at this
    rw [← Set.preimage_compl, this]
  rw [h]
  constructor
  · intro hb
    have := hK'.isBounded_preimage hb
    rwa [Set.preimage_image_eq _ e.injective] at this
  · exact hK.isBounded_image

/-- 囲まれた部分は連続な線形同型で移る：連続な線形同型 e : E → F による，B で囲まれた部分
（B 上にない点のうち，Bᶜ の連結成分が有界なもの全体の閉包）の逆像は，e⁻¹(B) で囲まれた部分。
`preimage_closure_enclosed_of_lipschitzWith` で e が連続な線形同型の場合。 -/
theorem preimage_closure_enclosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (B : Set F) :
    e ⁻¹' closure {P | P ∉ B ∧ Bornology.IsBounded (connectedComponentIn Bᶜ P)} =
      closure {p | p ∉ e ⁻¹' B ∧ Bornology.IsBounded (connectedComponentIn (e ⁻¹' B)ᶜ p)} :=
  preimage_closure_enclosed_of_lipschitzWith e.toHomeomorph e.lipschitzWith e.antilipschitzWith B

/-- 囲まれた部分は斜交座標のとり方で移る：連続な線形同型 e : E → F と点 c について，
x ↦ e(x) + c（c を原点とする座標）による，B で囲まれた部分の逆像は，逆像で囲まれた部分。
`preimage_closure_enclosed_of_lipschitzWith` で e が線形同型と平行移動の合成の場合。 -/
theorem preimage_add_closure_enclosed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (c : F) (B : Set F) :
    (fun x ↦ e x + c) ⁻¹' closure {P | P ∉ B ∧ Bornology.IsBounded (connectedComponentIn Bᶜ P)} =
      closure {p | p ∉ (fun x ↦ e x + c) ⁻¹' B ∧
        Bornology.IsBounded (connectedComponentIn ((fun x ↦ e x + c) ⁻¹' B)ᶜ p)} :=
  preimage_closure_enclosed_of_lipschitzWith
    (e.toHomeomorph.trans (IsometryEquiv.addRight c).toHomeomorph)
    ((IsometryEquiv.addRight c).isometry.lipschitzWith.comp e.lipschitzWith)
    ((IsometryEquiv.addRight c).isometry.antilipschitzWith.comp e.antilipschitzWith) B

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

end NyushiMath
