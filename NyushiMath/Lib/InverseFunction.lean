module

public import Mathlib

/-!
# 逆関数

受験数学で証明なしに使われる逆関数の性質のうち，Mathlib に（その形では）ないもの。

- 逆関数の単調性：f が狭義単調増加（減少）なら，その逆関数 g も狭義単調増加（減少）で，
  g による f の値域の像はもとの定義域。
- 逆関数の連続性：f が区間で連続かつ狭義単調なら，逆関数 g は f の値域で連続。
- 逆関数の微分：f'(g(y)) ≠ 0 なら g'(y) = 1/f'(g(y))。
- 逆関数の存在：f が1対1なら，値域で f と互いに逆になる関数 g がある。

g が I 上で f の逆関数であることは，`NyushiMath.integral_inverse` と同じく
「I の各 x で g(f(x)) = x」の形で仮定する（I が区間で f が連続なら，値域 f(I) での g の値はこれで
決まる）。Mathlib には `StrictMonoOn.orderIso`・`HasDerivAt.of_local_left_inverse`・
`Function.invFunOn` などの部品はあるが，逆関数の主張の形にしたものはない。
-/

@[expose] public section

namespace NyushiMath

open Set Filter Topology

/-- 逆関数の単調性（増加）：f が I で狭義単調増加で，g が I 上で f の逆関数（I の各 x で
g(f(x)) = x）のとき，g は f の値域 f(I) で狭義単調増加で，g による f(I) の像は I。 -/
theorem strictMonoOn_inverse {f g : ℝ → ℝ} {I : Set ℝ} (hmono : StrictMonoOn f I)
    (hg : ∀ x ∈ I, g (f x) = x) : StrictMonoOn g (f '' I) ∧ g '' (f '' I) = I := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ h
    rw [hg x₁ hx₁, hg x₂ hx₂]
    exact (hmono.lt_iff_lt hx₁ hx₂).1 h
  · rw [image_image]
    exact (image_congr hg).trans (image_id' I)

/-- 逆関数の単調性（減少）：f が I で狭義単調減少で，g が I 上で f の逆関数のとき，g は f の値域
f(I) で狭義単調減少で，g による f(I) の像は I。 -/
theorem strictAntiOn_inverse {f g : ℝ → ℝ} {I : Set ℝ} (hanti : StrictAntiOn f I)
    (hg : ∀ x ∈ I, g (f x) = x) : StrictAntiOn g (f '' I) ∧ g '' (f '' I) = I := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ h
    rw [hg x₁ hx₁, hg x₂ hx₂]
    exact (hanti.lt_iff_gt hx₁ hx₂).1 h
  · rw [image_image]
    exact (image_congr hg).trans (image_id' I)

/-- 逆関数の連続性（増加）：f が区間 I で連続かつ狭義単調増加で，g が I 上で f の逆関数のとき，
g は f の値域 f(I) で連続（g は f(I) から区間 I の上への順序同型）。 -/
theorem continuousOn_inverse_of_strictMonoOn {f g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ContinuousOn f I) (hmono : StrictMonoOn f I) (hg : ∀ x ∈ I, g (f x) = x) :
    ContinuousOn g (f '' I) := by
  have : (f '' I).OrdConnected := (hI.isPreconnected.image f hf).ordConnected
  obtain ⟨hgm, himage⟩ := strictMonoOn_inverse hmono hg
  have : (g '' (f '' I)).OrdConnected := by rw [himage]; exact hI
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp (hgm.orderIso g _).continuous

/-- 逆関数の連続性：f が区間 I で連続かつ狭義単調（増加または減少）で，g が I 上で f の逆関数の
とき，g は f の値域 f(I) で連続（減少のときは増加関数 -f とその逆関数 y ↦ g(-y) に帰着する）。 -/
theorem continuousOn_inverse {f g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ContinuousOn f I) (hmono : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hg : ∀ x ∈ I, g (f x) = x) : ContinuousOn g (f '' I) := by
  rcases hmono with hmono | hanti
  · exact continuousOn_inverse_of_strictMonoOn hI hf hmono hg
  · have h := continuousOn_inverse_of_strictMonoOn (g := fun y ↦ g (-y)) hI hf.neg hanti.neg
      fun x hx ↦ by rw [Pi.neg_apply, neg_neg, hg x hx]
    have hmaps : MapsTo (fun y ↦ -y) (f '' I) ((-f) '' I) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    refine (h.comp continuousOn_neg hmaps).congr fun y _ ↦ ?_
    simp only [Function.comp_apply, neg_neg]

/-- 逆関数の微分：f が区間 I で連続かつ狭義単調で，g が I 上で f の逆関数のとき，f の値域 f(I) の
内部の点 y で，f が g(y) で微分可能で f'(g(y)) ≠ 0 ならば，g は y で微分可能で
g'(y) = 1/f'(g(y))。 -/
theorem hasDerivAt_inverse {f g : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ContinuousOn f I) (hmono : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hg : ∀ x ∈ I, g (f x) = x) {y f' : ℝ} (hy : f '' I ∈ 𝓝 y) (hf' : HasDerivAt f f' (g y))
    (hf'0 : f' ≠ 0) : HasDerivAt g f'⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse ((continuousOn_inverse hI hf hmono hg).continuousAt hy)
    hf' hf'0 ?_
  filter_upwards [hy] with z ⟨x, hx, hz⟩
  rw [← hz, hg x hx]

/-- 逆関数の存在：f が I で1対1（狭義単調なら1対1）ならば，f の値域 f(I) を I に写し，そこで f と
互いに逆になる関数 g がある。 -/
theorem exists_inverse {f : ℝ → ℝ} {I : Set ℝ} (hinj : InjOn f I) :
    ∃ g : ℝ → ℝ, MapsTo g (f '' I) I ∧ InvOn g f I (f '' I) :=
  ⟨Function.invFunOn f I, fun _ ⟨x, hx, h⟩ ↦ Function.invFunOn_mem ⟨x, hx, h⟩,
    hinj.leftInvOn_invFunOn, (surjOn_image f I).rightInvOn_invFunOn⟩

/-- 逆関数の単調性（区間 [a, b]）：f が a ≤ x ≤ b で連続かつ狭義単調増加で，g が [a, b] 上で f の
逆関数のとき，g は f(a) ≤ y ≤ f(b) で狭義単調増加で，その像は [a, b]。`strictMonoOn_inverse` で
I = [a, b] の場合（値域は中間値の定理で [f(a), f(b)]）。 -/
theorem strictMonoOn_inverse_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b))
    (hg : ∀ x ∈ Icc a b, g (f x) = x) :
    StrictMonoOn g (Icc (f a) (f b)) ∧ g '' Icc (f a) (f b) = Icc a b := by
  rw [← hf.image_Icc_of_monotoneOn hab hmono.monotoneOn]
  exact strictMonoOn_inverse hmono hg

/-- 逆関数の連続性（区間 [a, b]）：f が a ≤ x ≤ b で連続かつ狭義単調増加で，g が [a, b] 上で f の
逆関数のとき，g は f(a) ≤ y ≤ f(b) で連続。`continuousOn_inverse` で I = [a, b] の場合。 -/
theorem continuousOn_inverse_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b))
    (hg : ∀ x ∈ Icc a b, g (f x) = x) : ContinuousOn g (Icc (f a) (f b)) := by
  rw [← hf.image_Icc_of_monotoneOn hab hmono.monotoneOn]
  exact continuousOn_inverse ordConnected_Icc hf (.inl hmono) hg

/-- 逆関数の微分（区間 [a, b]）：f が a ≤ x ≤ b で連続かつ狭義単調増加で，g が [a, b] 上で f の
逆関数のとき，f(a) < y < f(b) で f が g(y) で微分可能で f'(g(y)) ≠ 0 ならば g'(y) = 1/f'(g(y))。
`hasDerivAt_inverse` で I = [a, b] の場合。 -/
theorem hasDerivAt_inverse_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b))
    (hg : ∀ x ∈ Icc a b, g (f x) = x) {y f' : ℝ} (hy : y ∈ Ioo (f a) (f b))
    (hf' : HasDerivAt f f' (g y)) (hf'0 : f' ≠ 0) : HasDerivAt g f'⁻¹ y := by
  refine hasDerivAt_inverse ordConnected_Icc hf (.inl hmono) hg ?_ hf' hf'0
  rw [hf.image_Icc_of_monotoneOn hab hmono.monotoneOn]
  exact Icc_mem_nhds hy.1 hy.2

end NyushiMath
