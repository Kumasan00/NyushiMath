module

public import Mathlib

/-!
# 中間値の定理と単調性

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 区間で連続かつ狭義単調な関数 h について，h(x) = c の解は（端点の値が c をはさめば）ただ1つ。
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
