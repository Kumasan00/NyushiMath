module

public import Mathlib

/-!
# 中間値の定理と単調性

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 区間で連続かつ狭義単調な関数 h について，h(x) = c の解は（端点の値が c をはさめば）ただ1つ。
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

end NyushiMath
