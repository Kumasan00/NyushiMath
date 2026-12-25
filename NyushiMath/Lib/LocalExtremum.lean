module

public import Mathlib

/-!
# 増減表から極値を読む

受験数学で（増減表から極値を読むときに）暗黙に使われるが Mathlib に（その形では）ないもの。

- 点 θ の片側の近くで f の値が f(θ) より大きければ θ で極大でない，小さければ極小でない。
- 区間 [a, b] で f が狭義単調なら，f は a < θ < b で極値をとらない（増減表で単調に増加・減少し続ける点）。
  片側の値を比べるので，極大でないこと・極小でないことの一方は区間の端点 θ = a または θ = b でも言える
  （増加なら θ = a で極大でなく，θ = b で極小でない。減少なら θ = a で極小でなく，θ = b で極大でない）。
- 増減表から極大・極小をとる点の集合を読む：増加 → 減少なら，極大となるのは増減の変わる点だけで極小となる
  点はない。増加 → 減少 → 増加なら，極大・極小となるのはそれぞれ1点だけ（増減が逆の場合も）。定義域は
  開集合 D（x > 0，a < x < b など）と実数全体。

Mathlib には極値であることを示す側（`IsLocalMax` を導く定理）はあるが，極値でないことを示す形は
なく，極値をとる点の集合の形もない。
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

/-- a ≦ θ < b とし，区間 [a, b] で f が狭義単調増加なら，f は θ で極大でない（θ = a でもよい）。
`not_isLocalMax_of_right` で右側の値を比べる場合。 -/
theorem not_isLocalMax_of_strictMonoOn {f : ℝ → ℝ} {a b θ : ℝ} (hθ : θ ∈ Ico a b)
    (hf : StrictMonoOn f (Icc a b)) : ¬IsLocalMax f θ := by
  refine not_isLocalMax_of_right ?_
  filter_upwards [Ioo_mem_nhdsGT hθ.2] with y hy
  exact hf (Ico_subset_Icc_self hθ) ⟨hθ.1.trans hy.1.le, hy.2.le⟩ hy.1

/-- a < θ ≦ b とし，区間 [a, b] で f が狭義単調増加なら，f は θ で極小でない（θ = b でもよい）。
`not_isLocalMin_of_left` で左側の値を比べる場合。 -/
theorem not_isLocalMin_of_strictMonoOn {f : ℝ → ℝ} {a b θ : ℝ} (hθ : θ ∈ Ioc a b)
    (hf : StrictMonoOn f (Icc a b)) : ¬IsLocalMin f θ := by
  refine not_isLocalMin_of_left ?_
  filter_upwards [Ioo_mem_nhdsLT hθ.1] with y hy
  exact hf ⟨hy.1.le, hy.2.le.trans hθ.2⟩ (Ioc_subset_Icc_self hθ) hy.2

/-- a < θ ≦ b とし，区間 [a, b] で f が狭義単調減少なら，f は θ で極大でない（θ = b でもよい）。
`not_isLocalMax_of_left` で左側の値を比べる場合。 -/
theorem not_isLocalMax_of_strictAntiOn {f : ℝ → ℝ} {a b θ : ℝ} (hθ : θ ∈ Ioc a b)
    (hf : StrictAntiOn f (Icc a b)) : ¬IsLocalMax f θ := by
  refine not_isLocalMax_of_left ?_
  filter_upwards [Ioo_mem_nhdsLT hθ.1] with y hy
  exact hf ⟨hy.1.le, hy.2.le.trans hθ.2⟩ (Ioc_subset_Icc_self hθ) hy.2

/-- a ≦ θ < b とし，区間 [a, b] で f が狭義単調減少なら，f は θ で極小でない（θ = a でもよい）。
`not_isLocalMin_of_right` で右側の値を比べる場合。 -/
theorem not_isLocalMin_of_strictAntiOn {f : ℝ → ℝ} {a b θ : ℝ} (hθ : θ ∈ Ico a b)
    (hf : StrictAntiOn f (Icc a b)) : ¬IsLocalMin f θ := by
  refine not_isLocalMin_of_right ?_
  filter_upwards [Ioo_mem_nhdsGT hθ.2] with y hy
  exact hf (Ico_subset_Icc_self hθ) ⟨hθ.1.trans hy.1.le, hy.2.le⟩ hy.1

/-! ### 極大・極小をとる点の集合 -/

/-- 増減表の山の頂点：開集合 D の点 c の左で f が狭義単調増加，右で狭義単調減少なら，f は c で極大で，
極小でない。 -/
theorem isLocalMax_and_not_isLocalMin {f : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {c : ℝ}
    (hc : c ∈ D) (h₁ : StrictMonoOn f (D ∩ Iic c)) (h₂ : StrictAntiOn f (D ∩ Ici c)) :
    IsLocalMax f c ∧ ¬IsLocalMin f c := by
  have hDc : ∀ᶠ y in 𝓝 c, y ∈ D := hD.mem_nhds hc
  constructor
  · filter_upwards [hDc] with y hy
    rcases le_total y c with h | h
    · exact h₁.monotoneOn ⟨hy, h⟩ ⟨hc, self_mem_Iic⟩ h
    · exact h₂.antitoneOn ⟨hc, self_mem_Ici⟩ ⟨hy, h⟩ h
  · refine not_isLocalMin_of_right ?_
    filter_upwards [nhdsWithin_le_nhds hDc, self_mem_nhdsWithin] with y hy hcy
    exact h₂ ⟨hc, self_mem_Ici⟩ ⟨hy, Ioi_subset_Ici_self hcy⟩ hcy

/-- x のまわりで f が狭義単調増加なら，f は x で極大でも極小でもない。 -/
theorem not_isLocalExtr_of_strictMonoOn {f : ℝ → ℝ} {U : Set ℝ} {x : ℝ} (hU : U ∈ 𝓝 x)
    (hf : StrictMonoOn f U) : ¬IsLocalMax f x ∧ ¬IsLocalMin f x := by
  have hx := mem_of_mem_nhds hU
  constructor
  · refine not_isLocalMax_of_right ?_
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hy hxy
    exact hf hx hy hxy
  · refine not_isLocalMin_of_left ?_
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hy hxy
    exact hf hy hx hxy

/-- x のまわりで f が狭義単調減少なら，f は x で極大でも極小でもない。`not_isLocalExtr_of_strictMonoOn` を
-f に使ったもの。 -/
theorem not_isLocalExtr_of_strictAntiOn {f : ℝ → ℝ} {U : Set ℝ} {x : ℝ} (hU : U ∈ 𝓝 x)
    (hf : StrictAntiOn f U) : ¬IsLocalMax f x ∧ ¬IsLocalMin f x := by
  have h := not_isLocalExtr_of_strictMonoOn (f := fun y ↦ -f y) hU hf.neg
  exact ⟨fun h' ↦ h.2 h'.neg, fun h' ↦ h.1 h'.neg⟩

/-- 増減表（増加 → 減少）：開集合 D の点 c の左で f が狭義単調増加，右で狭義単調減少なら，D で f が極大と
なるのは c だけで，極小となる点はない。 -/
theorem sep_isLocalExtr_eq_of_mono_anti {f : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {c : ℝ}
    (hc : c ∈ D) (h₁ : StrictMonoOn f (D ∩ Iic c)) (h₂ : StrictAntiOn f (D ∩ Ici c)) :
    {x ∈ D | IsLocalMax f x} = {c} ∧ {x ∈ D | IsLocalMin f x} = ∅ := by
  obtain ⟨hmax, hmin⟩ := isLocalMax_and_not_isLocalMin hD hc h₁ h₂
  have h {x : ℝ} (hx : x ∈ D) (hxc : x ≠ c) : ¬IsLocalMax f x ∧ ¬IsLocalMin f x := by
    rcases hxc.lt_or_gt with hxc | hxc
    · exact not_isLocalExtr_of_strictMonoOn (inter_mem (hD.mem_nhds hx) (Iic_mem_nhds hxc)) h₁
    · exact not_isLocalExtr_of_strictAntiOn (inter_mem (hD.mem_nhds hx) (Ici_mem_nhds hxc)) h₂
  refine ⟨Subset.antisymm (fun x hx ↦ by_contra fun hxc ↦ (h hx.1 hxc).1 hx.2) ?_,
    eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  · rintro _ rfl
    exact ⟨hc, hmax⟩
  · rcases eq_or_ne x c with rfl | hxc
    · exact hmin hx.2
    · exact (h hx.1 hxc).2 hx.2

/-- 増減表（減少 → 増加）：開集合 D の点 c の左で f が狭義単調減少，右で狭義単調増加なら，D で f が極小と
なるのは c だけで，極大となる点はない。`sep_isLocalExtr_eq_of_mono_anti` を -f に使ったもの。 -/
theorem sep_isLocalExtr_eq_of_anti_mono {f : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {c : ℝ}
    (hc : c ∈ D) (h₁ : StrictAntiOn f (D ∩ Iic c)) (h₂ : StrictMonoOn f (D ∩ Ici c)) :
    {x ∈ D | IsLocalMin f x} = {c} ∧ {x ∈ D | IsLocalMax f x} = ∅ := by
  have hneg (x : ℝ) : IsLocalMax (fun y ↦ -f y) x ↔ IsLocalMin f x :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  have hneg' (x : ℝ) : IsLocalMin (fun y ↦ -f y) x ↔ IsLocalMax f x :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  have h := sep_isLocalExtr_eq_of_mono_anti (f := fun x ↦ -f x) hD hc h₁.neg h₂.neg
  simp only [hneg, hneg'] at h
  exact h

/-- 増減表（増加 → 減少 → 増加）：開集合 D の点 p < q について，f が p の左で狭義単調増加，p と q の間で
狭義単調減少，q の右で狭義単調増加なら，D で f が極大となるのは p だけ，極小となるのは q だけ。 -/
theorem sep_isLocalExtr_eq_of_mono_anti_mono {f : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {p q : ℝ}
    (hp : p ∈ D) (hq : q ∈ D) (hpq : p < q) (h₁ : StrictMonoOn f (D ∩ Iic p))
    (h₂ : StrictAntiOn f (D ∩ Icc p q)) (h₃ : StrictMonoOn f (D ∩ Ici q)) :
    {x ∈ D | IsLocalMax f x} = {p} ∧ {x ∈ D | IsLocalMin f x} = {q} := by
  -- x < q では山型（p で極大），x > p では谷型（q で極小）
  have hl := sep_isLocalExtr_eq_of_mono_anti (hD.inter isOpen_Iio) ⟨hp, hpq⟩
    (h₁.mono fun x hx ↦ ⟨hx.1.1, hx.2⟩) (h₂.mono fun x hx ↦ ⟨hx.1.1, hx.2, hx.1.2.le⟩)
  have hr := sep_isLocalExtr_eq_of_mono_anti (f := fun x ↦ -f x) (hD.inter isOpen_Ioi) ⟨hq, hpq⟩
    (h₂.neg.mono fun x hx ↦ ⟨hx.1.1, hx.1.2.le, hx.2⟩) (h₃.neg.mono fun x hx ↦ ⟨hx.1.1, hx.2⟩)
  constructor
  · refine Subset.antisymm (fun x ⟨hx, hm⟩ ↦ ?_) ?_
    · rcases lt_or_ge x q with h | h
      · exact hl.1.subset ⟨⟨hx, h⟩, hm⟩
      · exact (hr.2.subset ⟨⟨hx, hpq.trans_le h⟩, hm.neg⟩).elim
    · rintro _ rfl
      exact ⟨hp, (hl.1.superset rfl).2⟩
  · refine Subset.antisymm (fun x ⟨hx, hm⟩ ↦ ?_) ?_
    · rcases le_or_gt x p with h | h
      · exact (hl.2.subset ⟨⟨hx, h.trans_lt hpq⟩, hm⟩).elim
      · exact hr.1.subset ⟨⟨hx, h⟩, hm.neg⟩
    · rintro _ rfl
      exact ⟨hq, by simpa using (hr.1.superset rfl).2.neg⟩

/-- 増減表（減少 → 増加 → 減少）：開集合 D の点 p < q について，f が p の左で狭義単調減少，p と q の間で
狭義単調増加，q の右で狭義単調減少なら，D で f が極小となるのは p だけ，極大となるのは q だけ。
`sep_isLocalExtr_eq_of_mono_anti_mono` を -f に使ったもの。 -/
theorem sep_isLocalExtr_eq_of_anti_mono_anti {f : ℝ → ℝ} {D : Set ℝ} (hD : IsOpen D) {p q : ℝ}
    (hp : p ∈ D) (hq : q ∈ D) (hpq : p < q) (h₁ : StrictAntiOn f (D ∩ Iic p))
    (h₂ : StrictMonoOn f (D ∩ Icc p q)) (h₃ : StrictAntiOn f (D ∩ Ici q)) :
    {x ∈ D | IsLocalMin f x} = {p} ∧ {x ∈ D | IsLocalMax f x} = {q} := by
  have hneg (x : ℝ) : IsLocalMax (fun y ↦ -f y) x ↔ IsLocalMin f x :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  have hneg' (x : ℝ) : IsLocalMin (fun y ↦ -f y) x ↔ IsLocalMax f x :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  have h := sep_isLocalExtr_eq_of_mono_anti_mono (f := fun x ↦ -f x) hD hp hq hpq h₁.neg h₂.neg
    h₃.neg
  simp only [hneg, hneg'] at h
  exact h

/-- 増減表（増加 → 減少。実数全体）：極大となるのは c だけで，極小となる点はない。
`sep_isLocalExtr_eq_of_mono_anti` で D = ℝ の場合。 -/
theorem setOf_isLocalExtr_eq_of_mono_anti {f : ℝ → ℝ} {c : ℝ}
    (h₁ : StrictMonoOn f (Iic c)) (h₂ : StrictAntiOn f (Ici c)) :
    {x | IsLocalMax f x} = {c} ∧ {x | IsLocalMin f x} = ∅ := by
  simpa using
    sep_isLocalExtr_eq_of_mono_anti (f := f) isOpen_univ (mem_univ c) (by simpa) (by simpa)

/-- 増減表（減少 → 増加。実数全体）：極小となるのは c だけで，極大となる点はない。
`sep_isLocalExtr_eq_of_anti_mono` で D = ℝ の場合。 -/
theorem setOf_isLocalExtr_eq_of_anti_mono {f : ℝ → ℝ} {c : ℝ}
    (h₁ : StrictAntiOn f (Iic c)) (h₂ : StrictMonoOn f (Ici c)) :
    {x | IsLocalMin f x} = {c} ∧ {x | IsLocalMax f x} = ∅ := by
  simpa using
    sep_isLocalExtr_eq_of_anti_mono (f := f) isOpen_univ (mem_univ c) (by simpa) (by simpa)

/-- 増減表（増加 → 減少 → 増加。実数全体）：極大となるのは p だけ，極小となるのは q だけ。
`sep_isLocalExtr_eq_of_mono_anti_mono` で D = ℝ の場合。 -/
theorem setOf_isLocalExtr_eq_of_mono_anti_mono {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (h₁ : StrictMonoOn f (Iic p)) (h₂ : StrictAntiOn f (Icc p q)) (h₃ : StrictMonoOn f (Ici q)) :
    {x | IsLocalMax f x} = {p} ∧ {x | IsLocalMin f x} = {q} := by
  simpa using
    sep_isLocalExtr_eq_of_mono_anti_mono (f := f) isOpen_univ (mem_univ p) (mem_univ q) hpq
    (by simpa) (by simpa) (by simpa)

/-- 増減表（減少 → 増加 → 減少。実数全体）：極小となるのは p だけ，極大となるのは q だけ。
`sep_isLocalExtr_eq_of_anti_mono_anti` で D = ℝ の場合。 -/
theorem setOf_isLocalExtr_eq_of_anti_mono_anti {f : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (h₁ : StrictAntiOn f (Iic p)) (h₂ : StrictMonoOn f (Icc p q)) (h₃ : StrictAntiOn f (Ici q)) :
    {x | IsLocalMin f x} = {p} ∧ {x | IsLocalMax f x} = {q} := by
  simpa using
    sep_isLocalExtr_eq_of_anti_mono_anti (f := f) isOpen_univ (mem_univ p) (mem_univ q) hpq
    (by simpa) (by simpa) (by simpa)

end NyushiMath
