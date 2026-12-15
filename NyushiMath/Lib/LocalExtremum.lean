module

public import Mathlib

/-!
# 極値でないことを増減表で読む

受験数学で（増減表から極値を読むときに）暗黙に使われるが Mathlib に（その形では）ないもの。

- 点 θ の片側の近くで f の値が f(θ) より大きければ θ で極大でない，小さければ極小でない。
- a < θ < b で，区間 [a, b] で f が狭義単調なら，f は θ で極値をとらない（増減表で単調に増加・減少し続ける点）。

Mathlib には極値であることを示す側（`IsLocalMax` を導く定理）はあるが，極値でないことを示す形は
ない。
-/

@[expose] public section

namespace NyushiMath

open Filter Topology Set

/-- 点 θ の右側の近くで f の値が f(θ) より大きければ，f は θ で極大でない。 -/
theorem not_isLocalMax_of_right {f : ℝ → ℝ} {θ : ℝ} (h : ∀ᶠ y in 𝓝[>] θ, f θ < f y) :
    ¬IsLocalMax f θ := fun hm ↦ by
  obtain ⟨y, h₁, h₂⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and h).exists
  exact absurd h₂ (not_lt.2 h₁)

/-- 点 θ の左側の近くで f の値が f(θ) より大きければ，f は θ で極大でない。 -/
theorem not_isLocalMax_of_left {f : ℝ → ℝ} {θ : ℝ} (h : ∀ᶠ y in 𝓝[<] θ, f θ < f y) :
    ¬IsLocalMax f θ := fun hm ↦ by
  obtain ⟨y, h₁, h₂⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and h).exists
  exact absurd h₂ (not_lt.2 h₁)

/-- 点 θ の右側の近くで f の値が f(θ) より小さければ，f は θ で極小でない。 -/
theorem not_isLocalMin_of_right {f : ℝ → ℝ} {θ : ℝ} (h : ∀ᶠ y in 𝓝[>] θ, f y < f θ) :
    ¬IsLocalMin f θ := fun hm ↦ by
  obtain ⟨y, h₁, h₂⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and h).exists
  exact absurd h₂ (not_lt.2 h₁)

/-- 点 θ の左側の近くで f の値が f(θ) より小さければ，f は θ で極小でない。 -/
theorem not_isLocalMin_of_left {f : ℝ → ℝ} {θ : ℝ} (h : ∀ᶠ y in 𝓝[<] θ, f y < f θ) :
    ¬IsLocalMin f θ := fun hm ↦ by
  obtain ⟨y, h₁, h₂⟩ := ((hm.filter_mono nhdsWithin_le_nhds).and h).exists
  exact absurd h₂ (not_lt.2 h₁)

/-- a < θ < b とし，区間 [a, b] で f が狭義単調増加なら，f は θ で極大でない。
`not_isLocalMax_of_right` で右側の値を比べる場合。 -/
theorem not_isLocalMax_of_strictMonoOn {f : ℝ → ℝ} {a b θ : ℝ} (hθ : θ ∈ Ioo a b)
    (hf : StrictMonoOn f (Icc a b)) : ¬IsLocalMax f θ := by
  have hs := Icc_mem_nhds hθ.1 hθ.2
  refine not_isLocalMax_of_right ?_
  filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with y hy hθy
  exact hf (mem_of_mem_nhds hs) hy hθy

/-- a < θ < b とし，区間 [a, b] で f が狭義単調増加なら，f は θ で極小でない。
`not_isLocalMin_of_left` で左側の値を比べる場合。 -/
theorem not_isLocalMin_of_strictMonoOn {f : ℝ → ℝ} {a b θ : ℝ} (hθ : θ ∈ Ioo a b)
    (hf : StrictMonoOn f (Icc a b)) : ¬IsLocalMin f θ := by
  have hs := Icc_mem_nhds hθ.1 hθ.2
  refine not_isLocalMin_of_left ?_
  filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with y hy hyθ
  exact hf hy (mem_of_mem_nhds hs) hyθ

/-- a < θ < b とし，区間 [a, b] で f が狭義単調減少なら，f は θ で極大でない。
`not_isLocalMax_of_left` で左側の値を比べる場合。 -/
theorem not_isLocalMax_of_strictAntiOn {f : ℝ → ℝ} {a b θ : ℝ} (hθ : θ ∈ Ioo a b)
    (hf : StrictAntiOn f (Icc a b)) : ¬IsLocalMax f θ := by
  have hs := Icc_mem_nhds hθ.1 hθ.2
  refine not_isLocalMax_of_left ?_
  filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with y hy hyθ
  exact hf hy (mem_of_mem_nhds hs) hyθ

/-- a < θ < b とし，区間 [a, b] で f が狭義単調減少なら，f は θ で極小でない。
`not_isLocalMin_of_right` で右側の値を比べる場合。 -/
theorem not_isLocalMin_of_strictAntiOn {f : ℝ → ℝ} {a b θ : ℝ} (hθ : θ ∈ Ioo a b)
    (hf : StrictAntiOn f (Icc a b)) : ¬IsLocalMin f θ := by
  have hs := Icc_mem_nhds hθ.1 hθ.2
  refine not_isLocalMin_of_right ?_
  filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with y hy hθy
  exact hf (mem_of_mem_nhds hs) hy hθy

end NyushiMath
