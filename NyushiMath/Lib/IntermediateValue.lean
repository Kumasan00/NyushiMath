module

public import Mathlib

/-!
# 中間値の定理と単調性

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 区間で連続かつ狭義単調な関数 h について，h(x) = c の解は（端点の値が c をはさめば）ただ1つ。
- 増減表から読む方程式の解の個数：点 b の左で増加，右で減少する連続関数 f（山型）について，
  f(b) > k で，b の左右それぞれに f < k となる点があれば，f(x) = k の解は b の左右に1つずつ，
  ちょうど2個（谷型も）。定義域は区間 D（`OrdConnected`）で，端が開いていても ±∞ でもよい。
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
