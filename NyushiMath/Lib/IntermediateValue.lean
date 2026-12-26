module

public import Mathlib
import NyushiMath.Lib.IncreaseDecrease

/-!
# 中間値の定理と単調性

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 区間で連続かつ狭義単調な関数 h について，h(x) = c の解は（端点の値が c をはさめば）ただ1つ。
- 増減表から読む方程式の解の個数：点 b の左で増加，右で減少する連続関数 f（山型）について，
  f(b) > k で，b の左右それぞれに f < k となる点があれば，f(x) = k の解は b の左右に1つずつ，
  ちょうど2個（谷型も）。定義域は区間 D（`OrdConnected`）で，端が開いていても ±∞ でもよい。
- f(x) = k の解の個数：単調な区間では，k が値域に属せば1個，属さなければ0個。谷型では f(b) < k なら
  2個，f(b) = k なら1個，f(b) > k なら0個（山型も）。
- 1次式 f について，線分 PQ が f = 0 の平面（直線）と共有点をもつ ⇔ f(P)f(Q) ≤ 0。
-/

@[expose] public section

namespace NyushiMath

open Set

/-- 区間 [l, r] で連続かつ狭義単調増加な関数 h が h(l) ≤ c ≤ h(r) を満たせば，
[l, r] における h(x) = c の解はただ1つ（中間値の定理と単調性）。 -/
theorem existsUnique_eq_of_strictMonoOn {h : ℝ → ℝ} {l r c : ℝ} (hlr : l ≤ r)
    (hc : ContinuousOn h (Icc l r)) (hm : StrictMonoOn h (Icc l r)) (hl : h l ≤ c)
    (hr : c ≤ h r) :
    ∃ x₀, ∀ x, x ∈ Icc l r ∧ h x = c ↔ x = x₀ := by
  obtain ⟨x₀, hx₀, hx₀'⟩ := intermediate_value_Icc hlr hc ⟨hl, hr⟩
  refine ⟨x₀, fun x ↦ ⟨fun ⟨hx, hx'⟩ ↦ hm.injOn hx hx₀ (hx'.trans hx₀'.symm), ?_⟩⟩
  rintro rfl
  exact ⟨hx₀, hx₀'⟩

/-- 区間 [l, r] で連続かつ狭義単調減少な関数 h が h(l) ≥ c ≥ h(r) を満たせば，
[l, r] における h(x) = c の解はただ1つ（中間値の定理と単調性）。
`existsUnique_eq_of_strictMonoOn` を -h に使う。 -/
theorem existsUnique_eq_of_strictAntiOn {h : ℝ → ℝ} {l r c : ℝ} (hlr : l ≤ r)
    (hc : ContinuousOn h (Icc l r)) (hm : StrictAntiOn h (Icc l r)) (hl : c ≤ h l)
    (hr : h r ≤ c) :
    ∃ x₀, ∀ x, x ∈ Icc l r ∧ h x = c ↔ x = x₀ := by
  obtain ⟨x₀, hx₀⟩ := existsUnique_eq_of_strictMonoOn (h := fun x ↦ -h x) (c := -c) hlr hc.neg
    hm.neg (neg_le_neg hl) (neg_le_neg hr)
  exact ⟨x₀, fun x ↦ by simpa using hx₀ x⟩

/-- 増減表から読む方程式の解の個数（山型）：区間 D で連続な関数 f が，D の点 b の左で狭義単調増加，
右で狭義単調減少し，f(b) > k とする。b の左右それぞれに f(u) < k，f(v) < k となる D の点 u，v が
あれば，D における f(x) = k の解は b の左右に1つずつ，ちょうど2個（中間値の定理と単調性）。 -/
theorem eq_pair_of_strictMonoOn_of_strictAntiOn {f : ℝ → ℝ} {D : Set ℝ} (hD : D.OrdConnected)
    {b k : ℝ} (h₁ : StrictMonoOn f (D ∩ Iic b)) (h₂ : StrictAntiOn f (D ∩ Ici b))
    (hf : ContinuousOn f D) (hb : b ∈ D) (hkb : k < f b) {u v : ℝ} (hu : u ∈ D) (hub : u < b)
    (hfu : f u < k) (hv : v ∈ D) (hbv : b < v) (hfv : f v < k) :
    ∃ x₁ x₂, x₁ < b ∧ b < x₂ ∧ {x ∈ D | f x = k} = {x₁, x₂} := by
  -- 中間値の定理で [u, b]，[b, v] に解 x₁，x₂ をとる
  have hub' : Icc u b ⊆ D := hD.out hu hb
  have hbv' : Icc b v ⊆ D := hD.out hb hv
  obtain ⟨x₁, hx₁, hfx₁⟩ := intermediate_value_Icc hub.le (hf.mono hub') ⟨hfu.le, hkb.le⟩
  obtain ⟨x₂, hx₂, hfx₂⟩ := intermediate_value_Icc' hbv.le (hf.mono hbv') ⟨hfv.le, hkb.le⟩
  have hx₁b : x₁ < b := hx₁.2.lt_of_ne fun h ↦ hkb.ne (by rw [← h, hfx₁])
  have hbx₂ : b < x₂ := hx₂.1.lt_of_ne fun h ↦ hkb.ne (by rw [h, hfx₂])
  refine ⟨x₁, x₂, hx₁b, hbx₂, ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · -- 単調性より，解は b の左右に1つずつしかない
    rintro ⟨hx, hfx⟩
    rcases le_total x b with h | h
    · exact Or.inl (h₁.injOn ⟨hx, h⟩ ⟨hub' hx₁, hx₁b.le⟩ (hfx.trans hfx₁.symm))
    · exact Or.inr (h₂.injOn ⟨hx, h⟩ ⟨hbv' hx₂, hbx₂.le⟩ (hfx.trans hfx₂.symm))
  · rintro (rfl | rfl)
    · exact ⟨hub' hx₁, hfx₁⟩
    · exact ⟨hbv' hx₂, hfx₂⟩

/-- 増減表から読む方程式の解の個数（谷型）：区間 D で連続な関数 f が，D の点 b の左で狭義単調減少，
右で狭義単調増加し，f(b) < k とする。b の左右それぞれに f(u) > k，f(v) > k となる D の点 u，v が
あれば，D における f(x) = k の解は b の左右に1つずつ，ちょうど2個。
`eq_pair_of_strictMonoOn_of_strictAntiOn` を -f に使う。 -/
theorem eq_pair_of_strictAntiOn_of_strictMonoOn {f : ℝ → ℝ} {D : Set ℝ} (hD : D.OrdConnected)
    {b k : ℝ} (h₁ : StrictAntiOn f (D ∩ Iic b)) (h₂ : StrictMonoOn f (D ∩ Ici b))
    (hf : ContinuousOn f D) (hb : b ∈ D) (hkb : f b < k) {u v : ℝ} (hu : u ∈ D) (hub : u < b)
    (hfu : k < f u) (hv : v ∈ D) (hbv : b < v) (hfv : k < f v) :
    ∃ x₁ x₂, x₁ < b ∧ b < x₂ ∧ {x ∈ D | f x = k} = {x₁, x₂} := by
  obtain ⟨x₁, x₂, h₁₂⟩ := eq_pair_of_strictMonoOn_of_strictAntiOn (f := fun x ↦ -f x) (k := -k) hD
    h₁.neg h₂.neg hf.neg hb (neg_lt_neg hkb) hu hub (neg_lt_neg hfu) hv hbv (neg_lt_neg hfv)
  exact ⟨x₁, x₂, by simpa using h₁₂⟩

/-- 単調な区間での方程式の解の個数：f が D で単射（狭義単調など）なら，D における f(x) = k の解は，
k が D での f の値域に属せば1個，属さなければ0個。 -/
theorem encard_sep_eq_of_injOn {α β : Type*} {f : α → β} {D : Set α} (hf : InjOn f D) {k : β}
    {P : Prop} [Decidable P] (hP : k ∈ f '' D ↔ P) :
    {x ∈ D | f x = k}.encard = if P then 1 else 0 := by
  split_ifs with h
  · obtain ⟨x, hx, rfl⟩ := hP.2 h
    exact encard_eq_one.2 ⟨x, ext fun y ↦
      ⟨fun hy ↦ hf hy.1 hx hy.2, by rintro rfl; exact ⟨hx, rfl⟩⟩⟩
  · exact encard_eq_zero.2 (eq_empty_of_forall_notMem fun x hx ↦ h (hP.1 ⟨x, hx.1, hx.2⟩))

/-- 増減表から読む方程式の解の個数（谷型）：区間 D で連続な関数 f が，D の点 b の左で狭義単調減少，
右で狭義単調増加するとき，D における f(x) = k の解は，f(b) < k なら2個，f(b) = k なら1個，
f(b) > k なら0個。f(b) < k のときは，b の左右それぞれに f(u) > k，f(v) > k となる D の点 u，v が
あることを仮定する（`eq_pair_of_strictAntiOn_of_strictMonoOn`）。 -/
theorem encard_sep_eq_of_strictAntiOn_of_strictMonoOn {f : ℝ → ℝ} {D : Set ℝ}
    (hD : D.OrdConnected) {b k : ℝ} (h₁ : StrictAntiOn f (D ∩ Iic b))
    (h₂ : StrictMonoOn f (D ∩ Ici b)) (hf : ContinuousOn f D) (hb : b ∈ D)
    (hu : f b < k → ∃ u ∈ D, u < b ∧ k < f u) (hv : f b < k → ∃ v ∈ D, b < v ∧ k < f v) :
    {x ∈ D | f x = k}.encard = if f b < k then 2 else if f b = k then 1 else 0 := by
  split_ifs with h h'
  · obtain ⟨u, hu, hub, hfu⟩ := hu h
    obtain ⟨v, hv, hbv, hfv⟩ := hv h
    obtain ⟨x₁, x₂, hx₁, hx₂, hs⟩ :=
      eq_pair_of_strictAntiOn_of_strictMonoOn hD h₁ h₂ hf hb h hu hub hfu hv hbv hfv
    rw [hs, encard_pair (hx₁.trans hx₂).ne]
  · subst h'
    rw [sep_eq_singleton_of_strictAntiOn_of_strictMonoOn h₁ h₂ hb, encard_singleton]
  · refine encard_eq_zero.2 (eq_empty_of_forall_notMem fun x ⟨hx, hfx⟩ ↦ ?_)
    rcases eq_or_ne x b with rfl | hne
    · exact h' hfx
    · exact h (hfx ▸ lt_of_strictAntiOn_of_strictMonoOn h₁ h₂ hb hx hne)

/-- 増減表から読む方程式の解の個数（山型）：区間 D で連続な関数 f が，D の点 b の左で狭義単調増加，
右で狭義単調減少するとき，D における f(x) = k の解は，f(b) > k なら2個，f(b) = k なら1個，
f(b) < k なら0個。f(b) > k のときは，b の左右それぞれに f(u) < k，f(v) < k となる D の点 u，v が
あることを仮定する。`encard_sep_eq_of_strictAntiOn_of_strictMonoOn` を -f に使う。 -/
theorem encard_sep_eq_of_strictMonoOn_of_strictAntiOn {f : ℝ → ℝ} {D : Set ℝ}
    (hD : D.OrdConnected) {b k : ℝ} (h₁ : StrictMonoOn f (D ∩ Iic b))
    (h₂ : StrictAntiOn f (D ∩ Ici b)) (hf : ContinuousOn f D) (hb : b ∈ D)
    (hu : k < f b → ∃ u ∈ D, u < b ∧ f u < k) (hv : k < f b → ∃ v ∈ D, b < v ∧ f v < k) :
    {x ∈ D | f x = k}.encard = if k < f b then 2 else if f b = k then 1 else 0 := by
  have h := encard_sep_eq_of_strictAntiOn_of_strictMonoOn (f := fun x ↦ -f x) (k := -k) hD h₁.neg
    h₂.neg hf.neg hb (by simpa using hu) (by simpa using hv)
  simpa using h

/-- 増減表から読む，方程式の解がただ1つである条件（谷型）：
`encard_sep_eq_of_strictAntiOn_of_strictMonoOn` と同じ仮定のとき，D における f(x) = k の解がただ1つ
なのは，最小値 f(b) が k に等しいとき。 -/
theorem encard_sep_eq_one_iff_of_strictAntiOn_of_strictMonoOn {f : ℝ → ℝ} {D : Set ℝ}
    (hD : D.OrdConnected) {b k : ℝ} (h₁ : StrictAntiOn f (D ∩ Iic b))
    (h₂ : StrictMonoOn f (D ∩ Ici b)) (hf : ContinuousOn f D) (hb : b ∈ D)
    (hu : f b < k → ∃ u ∈ D, u < b ∧ k < f u) (hv : f b < k → ∃ v ∈ D, b < v ∧ k < f v) :
    {x ∈ D | f x = k}.encard = 1 ↔ f b = k := by
  rw [encard_sep_eq_of_strictAntiOn_of_strictMonoOn hD h₁ h₂ hf hb hu hv]
  split_ifs with h h' <;> simp_all [ne_of_lt]

/-- 線分と平面（直線）が共有点をもつ条件：1次式 f（アフィン写像）について，線分 xy が
f = 0 の平面（直線）と共有点をもつための条件は f(x)f(y) ≤ 0（両端の値が異符号または 0）。 -/
theorem exists_mem_segment_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (x y : E) : (∃ z ∈ segment ℝ x y, f z = 0) ↔ f x * f y ≤ 0 := by
  -- f による線分 xy の像は，f(x) と f(y) を結ぶ区間
  rw [← mem_image (f := f), image_segment, segment_eq_uIcc, mem_uIcc, mul_nonpos_iff]
  tauto

/-- 1次関数 (1 - t)p + tq が 0 ≤ t ≤ 1 の範囲で 0 になるための条件は pq ≤ 0（両端の値 p, q が
異符号または 0）。線分のパラメータ表示での形で，`exists_mem_segment_eq_zero_iff` で
f を ℝ 上の恒等写像，線分を p と q を結ぶものにした場合。 -/
theorem exists_Icc_linear_eq_zero_iff (p q : ℝ) :
    (∃ t ∈ Icc (0 : ℝ) 1, (1 - t) * p + t * q = 0) ↔ p * q ≤ 0 := by
  simpa [segment_eq_image] using exists_mem_segment_eq_zero_iff (AffineMap.id ℝ ℝ) p q

end NyushiMath
