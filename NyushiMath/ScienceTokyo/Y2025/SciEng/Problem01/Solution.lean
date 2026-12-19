module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral

/-!
# 東京科学大学 2025年度入試 理工学系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem01

/-- 関数 f(x) = x log(1 + x)（問題では x ≥ 0 に対して定める）。 -/
noncomputable def f (x : ℝ) : ℝ := x * Real.log (1 + x)

/-- y = g(x) (x ≥ 0) は y = φ(x) (x ≥ 0) の逆関数：g は x ≥ 0 を y ≥ 0 に写し，
x ≥ 0 の範囲で φ と互いに逆。 -/
def IsInverse (g φ : ℝ → ℝ) : Prop :=
  Set.MapsTo g (Set.Ici 0) (Set.Ici 0) ∧ Set.InvOn g φ (Set.Ici 0) (Set.Ici 0)

/-- 関数 P(x) = ∫₀ˣ √(1 + f(t)) dt（問題では x ≥ 0 に対して定める）。 -/
noncomputable def P (x : ℝ) : ℝ := ∫ t in 0..x, √(1 + f t)

/-- 関数 R(x) = ∫₀^{P(x)} 1/Q'(v) dv（Q は P の逆関数で定義域は x ≥ 0。Q'(0) は右微分係数。
問題では x ≥ 0 に対して定める）。 -/
noncomputable def R (Q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ v in 0..P x, 1 / derivWithin Q (Set.Ici 0) v

/-- 1 + x > 0 の範囲で f は連続。 -/
theorem continuousOn_f : ContinuousOn f (Set.Ioi (-1)) := by
  unfold f
  refine continuousOn_id.mul (ContinuousOn.log (by fun_prop) fun x hx ↦ ?_)
  have : (-1 : ℝ) < x := hx
  linarith

/-- x ≥ 0 のとき f(x) ≥ 0。 -/
theorem f_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x :=
  mul_nonneg hx (Real.log_nonneg (by linarith))

/-- f(0) = 0。 -/
theorem f_zero : f 0 = 0 := by simp [f]

/-- x > -1 で (x² - 1)/2 · log(1 + x) - (x² - 2x)/4 の導関数は x log(1 + x)。 -/
theorem hasDerivAt_antideriv {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun x ↦ (x ^ 2 - 1) / 2 * Real.log (1 + x) - (x ^ 2 - 2 * x) / 4)
      (x * Real.log (1 + x)) x := by
  have h₀ : (1 + x) ≠ 0 := by linarith
  have h₁ : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log h₀
  have h₂ : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) / 2) x x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const 1).div_const 2
  have h₃ : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 2 * x) / 4) ((2 * x - 2) / 4) x := by
    simpa using (((hasDerivAt_pow 2 x).sub ((hasDerivAt_id x).const_mul 2)).div_const 4)
  convert (h₂.mul h₁).sub h₃ using 1
  field_simp
  ring

/-- (1) ∫ x log(1 + x) dx = (x² - 1)/2 · log(1 + x) - (x² - 2x)/4 + C（C は積分定数）。 -/
theorem part1 (F : ℝ → ℝ) :
    (∀ x, -1 < x → HasDerivAt F (x * Real.log (1 + x)) x) ↔
      ∃ C, ∀ x, -1 < x →
        F x = (x ^ 2 - 1) / 2 * Real.log (1 + x) - (x ^ 2 - 2 * x) / 4 + C := by
  constructor
  · intro hF
    obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (f := fun x ↦ F x - ((x ^ 2 - 1) / 2 * Real.log (1 + x) - (x ^ 2 - 2 * x) / 4))
      (fun x hx ↦ ((hF x hx).sub (hasDerivAt_antideriv hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ((hF x hx).sub (hasDerivAt_antideriv hx)).deriv.trans (sub_self _))
    refine ⟨C, fun x hx ↦ ?_⟩
    have := hC x hx
    linarith
  · rintro ⟨C, hC⟩ x hx
    refine ((hasDerivAt_antideriv hx).add_const C).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hC y hy

/-- x ≥ 0 で狭義単調増加な関数 φ の逆関数 g は x ≥ 0 で狭義単調増加。 -/
theorem strictMonoOn_of_isInverse {g φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ici 0))
    (hg : IsInverse g φ) : StrictMonoOn g (Set.Ici 0) := by
  intro x hx y hy hxy
  by_contra h
  push Not at h
  have := hφ.monotoneOn (hg.1 hy) (hg.1 hx) h
  rw [hg.2.2 hx, hg.2.2 hy] at this
  linarith

/-- x ≥ 0 で狭義単調増加，φ(0) = 0 の関数 φ の逆関数 g は x ≥ 0 で連続。 -/
theorem continuousOn_of_isInverse {g φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ici 0))
    (hφ0 : φ 0 = 0) (hg : IsInverse g φ) : ContinuousOn g (Set.Ici 0) := by
  have hmono := strictMonoOn_of_isInverse hφ hg
  have himage : g '' Set.Ici 0 = Set.Ici 0 := by
    refine Set.Subset.antisymm hg.1.image_subset fun y (hy : 0 ≤ y) ↦ ⟨φ y, ?_, hg.2.1 hy⟩
    rw [← hφ0]
    exact hφ.monotoneOn Set.self_mem_Ici hy hy
  have hg0 : g 0 = 0 := by
    have := hg.2.1 (Set.self_mem_Ici (a := (0 : ℝ)))
    rwa [hφ0] at this
  intro x (hx : 0 ≤ x)
  rcases hx.eq_or_lt with rfl | hx
  · refine hmono.continuousWithinAt_right_of_image_mem_nhdsWithin self_mem_nhdsWithin ?_
    rw [himage, hg0]
    exact self_mem_nhdsWithin
  · refine (hmono.continuousAt_of_image_mem_nhds (Ici_mem_nhds hx) ?_).continuousWithinAt
    rw [himage]
    refine Ici_mem_nhds ?_
    rw [← hg0]
    exact hmono Set.self_mem_Ici hx.le hx

/-- x ≥ 0 で連続かつ狭義単調増加で φ(0) = 0 であり，どんな y ≥ 0 に対しても φ(x) ≥ y となる x ≥ 0
がある関数 φ には，逆関数 g が存在する（中間値の定理より φ は x ≥ 0 を y ≥ 0 の上に写す）。 -/
theorem exists_isInverse {φ : ℝ → ℝ} (hc : ContinuousOn φ (Set.Ici 0))
    (hφ : StrictMonoOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0)
    (hunb : ∀ y, 0 ≤ y → ∃ x, 0 ≤ x ∧ y ≤ φ x) : ∃ g, IsInverse g φ := by
  have hmaps : Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) := fun x (hx : 0 ≤ x) ↦ by
    change 0 ≤ φ x
    rw [← hφ0]
    exact hφ.monotoneOn Set.self_mem_Ici hx hx
  have hsurj : Set.SurjOn φ (Set.Ici 0) (Set.Ici 0) := by
    intro y (hy : 0 ≤ y)
    obtain ⟨x, hx, hyx⟩ := hunb y hy
    obtain ⟨z, hz, hzy⟩ := intermediate_value_Icc hx (hc.mono Set.Icc_subset_Ici_self)
      ⟨by rw [hφ0]; exact hy, hyx⟩
    exact ⟨z, hz.1, hzy⟩
  have hbij : Set.BijOn φ (Set.Ici 0) (Set.Ici 0) := ⟨hmaps, hφ.injOn, hsurj⟩
  exact ⟨Function.invFunOn φ (Set.Ici 0), hsurj.mapsTo_invFunOn, hbij.invOn_invFunOn⟩

/-- f は x ≥ 0 で狭義単調増加。 -/
theorem strictMonoOn_f : StrictMonoOn f (Set.Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  unfold f
  have h₁ : Real.log (1 + x) < Real.log (1 + y) := Real.log_lt_log (by linarith) (by linarith)
  have h₂ : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  nlinarith

/-- x > -1 で f'(x) = log(1 + x) + x/(1 + x)。 -/
theorem hasDerivAt_f {x : ℝ} (hx : -1 < x) :
    HasDerivAt f (Real.log (1 + x) + x / (1 + x)) x := by
  have h₀ : (1 + x) ≠ 0 := by linarith
  have h₁ : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_id x).const_add 1).log h₀
  rw [show f = fun x ↦ x * Real.log (1 + x) from rfl]
  convert (hasDerivAt_id' x).mul h₁ using 1
  ring

/-- f(1) = log 2。 -/
theorem f_one : f 1 = Real.log 2 := by norm_num [f]

/-- f(2) = 2 log 3。 -/
theorem f_two : f 2 = 2 * Real.log 3 := by norm_num [f]

/-- y = f(x) (x ≥ 0) の逆関数 g が存在する（x ≥ 2 で log(1 + x) ≥ log 3 > 1 より f(x) ≥ x）。 -/
theorem exists_isInverse_f : ∃ g, IsInverse g f := by
  refine exists_isInverse (continuousOn_f.mono fun x (hx : 0 ≤ x) ↦ show -1 < x by linarith)
    strictMonoOn_f f_zero fun y hy ↦ ⟨y + 2, by linarith, ?_⟩
  have h1 : 1 ≤ Real.log (1 + (y + 2)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  unfold f
  nlinarith

/-- (2) の g，a，b が存在する：g は f の逆関数，a = f(1)，b = f(2)。 -/
theorem exists_part2 : ∃ g a b, IsInverse g f ∧ 0 ≤ a ∧ 0 ≤ b ∧ g a = 1 ∧ g b = 2 := by
  obtain ⟨g, hg⟩ := exists_isInverse_f
  exact ⟨g, f 1, f 2, hg, f_nonneg zero_le_one, f_nonneg zero_le_two,
    hg.2.1 (Set.mem_Ici.2 zero_le_one), hg.2.1 (Set.mem_Ici.2 zero_le_two)⟩

/-- a = f(g(a)) = f(1) = log 2。 -/
theorem eq_log_two {g : ℝ → ℝ} (hg : IsInverse g f) {a : ℝ} (ha : 0 ≤ a) (hga : g a = 1) :
    a = Real.log 2 := by
  rw [← f_one, ← hga, hg.2.2 ha]

/-- b = f(g(b)) = f(2) = 2 log 3。 -/
theorem eq_two_log_three {g : ℝ → ℝ} (hg : IsInverse g f) {b : ℝ} (hb : 0 ≤ b) (hgb : g b = 2) :
    b = 2 * Real.log 3 := by
  rw [← f_two, ← hgb, hg.2.2 hb]

/-- x = f(t) と置換して，I = ∫₁² t f'(t) dt。 -/
theorem integral_g_eq {g : ℝ → ℝ} (hg : IsInverse g f) :
    ∫ x in f 1..f 2, g x = ∫ t in (1 : ℝ)..2, t * (Real.log (1 + t) + t / (1 + t)) := by
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt f (Real.log (1 + t) + t / (1 + t)) t :=
    fun t ht ↦ hasDerivAt_f (by rw [Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.1])
  rw [← intervalIntegral.integral_comp_mul_deriv' hderiv ?_ ?_]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [Function.comp_apply]
    rw [hg.2.1 (show (0 : ℝ) ≤ t by linarith [ht.1])]
  · rw [Set.uIcc_of_le (by norm_num)]
    refine ContinuousOn.add (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_) <;> linarith [ht.1]
  · refine (continuousOn_of_isInverse strictMonoOn_f f_zero hg).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact f_nonneg (by linarith [ht.1])

/-- 部分積分により，∫₁² t f'(t) dt = [t f(t)]₁² - ∫₁² f(t) dt。 -/
theorem integral_mul_deriv_f :
    ∫ t in (1 : ℝ)..2, t * (Real.log (1 + t) + t / (1 + t)) =
      2 * f 2 - 1 * f 1 - ∫ t in (1 : ℝ)..2, f t := by
  have hI : Set.uIcc (1 : ℝ) 2 ⊆ Set.Ioi (-1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    exact show (-1 : ℝ) < t by linarith [ht.1]
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 1) (b := 2)
    (u := id) (u' := fun _ ↦ 1) (v := f) (v' := fun t ↦ Real.log (1 + t) + t / (1 + t))
    (fun t _ ↦ hasDerivAt_id t) (fun t ht ↦ hasDerivAt_f (hI ht)) intervalIntegrable_const ?_
  · simpa using this
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.add (ContinuousOn.log (by fun_prop) fun t ht ↦ ?_)
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_) <;>
      · have : (-1 : ℝ) < t := hI ht
        linarith

/-- (1) より ∫₁² f(t) dt = (3/2) log 3 - 1/4。 -/
theorem integral_f_one_two : ∫ t in (1 : ℝ)..2, f t = 3 / 2 * Real.log 3 - 1 / 4 := by
  have hI : Set.uIcc (1 : ℝ) 2 ⊆ Set.Ioi (-1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    exact show (-1 : ℝ) < t by linarith [ht.1]
  rw [show (fun t ↦ f t) = fun t ↦ t * Real.log (1 + t) from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hasDerivAt_antideriv (hI ht))
    ((continuousOn_f.mono hI).intervalIntegrable)]
  norm_num

/-- (2) g(a) = 1，g(b) = 2 のとき I = ∫ₐᵇ g(x) dx = (5/2) log 3 - log 2 + 1/4。 -/
theorem part2 (g : ℝ → ℝ) (hg : IsInverse g f) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hga : g a = 1) (hgb : g b = 2) :
    ∫ x in a..b, g x = 5 / 2 * Real.log 3 - Real.log 2 + 1 / 4 := by
  rw [eq_log_two hg ha hga, eq_two_log_three hg hb hgb, ← f_one, ← f_two, integral_g_eq hg,
    integral_mul_deriv_f, integral_f_one_two, f_one, f_two]
  ring

/-- 1 + t > 0 の範囲で √(1 + f(t)) は連続。 -/
theorem continuousOn_sqrt_one_add_f : ContinuousOn (fun t ↦ √(1 + f t)) (Set.Ioi (-1)) :=
  (continuousOn_const.add continuousOn_f).sqrt

/-- x > -1 のとき，0 と x の間の閉区間は t > -1 の範囲に入る。 -/
theorem uIcc_zero_subset_Ioi {x : ℝ} (hx : -1 < x) : Set.uIcc 0 x ⊆ Set.Ioi (-1) := by
  intro t ht
  rcases Set.mem_uIcc.1 ht with ⟨h₁, -⟩ | ⟨h₁, -⟩
  · exact show (-1 : ℝ) < t by linarith
  · exact show (-1 : ℝ) < t by linarith

/-- 微分積分学の基本定理より，P'(u) = √(1 + f(u))。 -/
theorem hasDerivAt_P {u : ℝ} (hu : -1 < u) : HasDerivAt P (√(1 + f u)) u := by
  unfold P
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuousOn_sqrt_one_add_f.mono (uIcc_zero_subset_Ioi hu)).intervalIntegrable)
    (continuousOn_sqrt_one_add_f.stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (continuousOn_sqrt_one_add_f.continuousAt (Ioi_mem_nhds hu))

/-- P(0) = 0。 -/
theorem P_zero : P 0 = 0 := by simp [P]

/-- P'(u) = √(1 + f(u)) > 0 より，P は x ≥ 0 で狭義単調増加。 -/
theorem strictMonoOn_P : StrictMonoOn P (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun u (hu : 0 ≤ u) ↦ (hasDerivAt_P (by linarith)).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hu : 0 < u := hu
  rw [(hasDerivAt_P (by linarith)).deriv]
  exact Real.sqrt_pos.2 (by linarith [f_nonneg hu.le])

/-- x ≥ 0 のとき P(x) ≥ 0。 -/
theorem P_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P x := by
  rw [← P_zero]
  exact strictMonoOn_P.monotoneOn Set.self_mem_Ici hx hx

/-- x ≥ 0 のとき P(x) ≥ x（0 ≤ t ≤ x で √(1 + f(t)) ≥ 1）。 -/
theorem le_P {x : ℝ} (hx : 0 ≤ x) : x ≤ P x := by
  have hi : IntervalIntegrable (fun t ↦ √(1 + f t)) MeasureTheory.volume 0 x :=
    (continuousOn_sqrt_one_add_f.mono (uIcc_zero_subset_Ioi (by linarith))).intervalIntegrable
  have := intervalIntegral.integral_mono_on hx intervalIntegrable_const hi
    fun t ht ↦ Real.one_le_sqrt.2 (by linarith [f_nonneg ht.1])
  simpa [P] using this

/-- y = P(x) (x ≥ 0) の逆関数 Q が存在する。 -/
theorem exists_isInverse_P : ∃ Q, IsInverse Q P :=
  exists_isInverse
    (fun u (hu : 0 ≤ u) ↦ (hasDerivAt_P (by linarith)).continuousAt.continuousWithinAt)
    strictMonoOn_P P_zero fun y hy ↦ ⟨y, hy, le_P hy⟩

/-- Q は x ≥ 0 で連続。 -/
theorem continuousOn_Q {Q : ℝ → ℝ} (hQ : IsInverse Q P) : ContinuousOn Q (Set.Ici 0) :=
  continuousOn_of_isInverse strictMonoOn_P P_zero hQ

/-- 逆関数の微分：v > 0 のとき Q'(v) = 1/P'(Q(v)) = 1/√(1 + f(Q(v)))。 -/
theorem hasDerivAt_Q {Q : ℝ → ℝ} (hQ : IsInverse Q P) {v : ℝ} (hv : 0 < v) :
    HasDerivAt Q (√(1 + f (Q v)))⁻¹ v := by
  have hQv : 0 ≤ Q v := hQ.1 (show (0 : ℝ) ≤ v from hv.le)
  refine HasDerivAt.of_local_left_inverse
    ((continuousOn_Q hQ).continuousAt (Ici_mem_nhds hv)) (hasDerivAt_P (by linarith))
    (Real.sqrt_pos.2 (by linarith [f_nonneg hQv])).ne' ?_
  filter_upwards [Ici_mem_nhds hv] with y hy
  exact hQ.2.2 hy

/-- v > 0 のとき 1/Q'(v) = √(1 + f(Q(v)))。 -/
theorem one_div_derivWithin_Q {Q : ℝ → ℝ} (hQ : IsInverse Q P) {v : ℝ} (hv : 0 < v) :
    1 / derivWithin Q (Set.Ici 0) v = √(1 + f (Q v)) := by
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hv), (hasDerivAt_Q hQ hv).deriv, one_div, inv_inv]

/-- R(x) = ∫₀^{P(x)} √(1 + f(Q(v))) dv。 -/
theorem R_eq_integral {Q : ℝ → ℝ} (hQ : IsInverse Q P) {x : ℝ} (hx : 0 ≤ x) :
    R Q x = ∫ v in 0..P x, √(1 + f (Q v)) := by
  unfold R
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv ↦ ?_)
  rw [Set.uIoc_of_le (P_nonneg hx)] at hv
  exact one_div_derivWithin_Q hQ hv.1

/-- v = P(u) と置換して，∫₀^{P(x)} √(1 + f(Q(v))) dv = ∫₀ˣ P'(u)² du = ∫₀ˣ (1 + f(u)) du。 -/
theorem integral_sqrt_comp_Q {Q : ℝ → ℝ} (hQ : IsInverse Q P) {x : ℝ} (hx : 0 ≤ x) :
    ∫ v in 0..P x, √(1 + f (Q v)) = ∫ u in 0..x, (1 + f u) := by
  have hI : Set.uIcc 0 x ⊆ Set.Ioi (-1) := uIcc_zero_subset_Ioi (by linarith)
  have hgcont : ContinuousOn (fun v ↦ √(1 + f (Q v))) (P '' Set.uIcc 0 x) := by
    refine (continuousOn_sqrt_one_add_f.comp (continuousOn_Q hQ) fun v hv ↦ ?_).mono ?_
    · exact show (-1 : ℝ) < Q v by linarith [show (0 : ℝ) ≤ Q v from hQ.1 hv]
    · rintro _ ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hx] at hu
      exact P_nonneg hu.1
  have := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := x) (f := P)
    (f' := fun u ↦ √(1 + f u)) (fun u hu ↦ hasDerivAt_P (hI hu))
    (continuousOn_sqrt_one_add_f.mono hI) hgcont
  rw [P_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hx] at hu
  simp only [Function.comp_apply]
  rw [hQ.2.1 (show (0 : ℝ) ≤ u from hu.1), Real.mul_self_sqrt (by linarith [f_nonneg hu.1])]

/-- (1) より ∫₀ˣ (1 + f(u)) du = x + (x² - 1)/2 · log(1 + x) - (x² - 2x)/4。 -/
theorem integral_one_add_f {x : ℝ} (hx : 0 ≤ x) :
    ∫ u in 0..x, (1 + f u) = x + ((x ^ 2 - 1) / 2 * Real.log (1 + x) - (x ^ 2 - 2 * x) / 4) := by
  have hI : Set.uIcc 0 x ⊆ Set.Ioi (-1) := uIcc_zero_subset_Ioi (by linarith)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuousOn_f.mono hI).intervalIntegrable),
    show (fun t ↦ f t) = fun t ↦ t * Real.log (1 + t) from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hasDerivAt_antideriv (hI ht))
      ((continuousOn_f.mono hI).intervalIntegrable)]
  simp

/-- (3) R(x) = (x² - 1)/2 · log(1 + x) - x²/4 + (3/2)x。 -/
theorem part3 (Q : ℝ → ℝ) (hQ : IsInverse Q P) (x : ℝ) (hx : 0 ≤ x) :
    R Q x = (x ^ 2 - 1) / 2 * Real.log (1 + x) - x ^ 2 / 4 + 3 / 2 * x := by
  rw [R_eq_integral hQ hx, integral_sqrt_comp_Q hQ hx, integral_one_add_f hx]
  ring

/-! ### 別解：面積 -/

namespace Alt.Area

open MeasureTheory

/-- g は f の逆関数なので，x ≥ 0，y ≥ 0 のとき y ≤ g(x) ⇔ f(y) ≤ x。 -/
theorem le_g_iff {g : ℝ → ℝ} (hg : IsInverse g f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ≤ g x ↔ f y ≤ x := by
  rw [← strictMonoOn_f.le_iff_le hy (hg.1 hx), hg.2.2 hx]

/-- f は可測。 -/
theorem measurable_f : Measurable f := by
  unfold f
  fun_prop

/-- g の x ≥ 0 の部分を x < 0 に g(0) で延長した関数は連続。 -/
theorem continuous_g_max {g : ℝ → ℝ} (hg : IsInverse g f) : Continuous fun x ↦ g (max x 0) :=
  (continuousOn_of_isInverse strictMonoOn_f f_zero hg).comp_continuous (by fun_prop)
    fun x ↦ le_max_right x 0

/-- 曲線 y = g(x) の下の部分（f(1) ≤ x ≤ f(2)，0 ≤ y ≤ g(x)）は，g を x < 0 に g(0) で延長しても
変わらない。 -/
theorem under_g_eq (g : ℝ → ℝ) :
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (f 1) (f 2) ∧ p.2 ∈ Set.Icc 0 (g p.1)} =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (f 1) (f 2) ∧ p.2 ∈ Set.Icc 0 (g (max p.1 0))} := by
  ext p
  refine and_congr_right fun hp ↦ ?_
  rw [max_eq_left ((f_nonneg zero_le_one).trans hp.1)]

/-- I = ∫ g(x) dx（f(1) ≤ x ≤ f(2)）は，曲線 y = g(x) の下の部分の面積。 -/
theorem area_under_g {g : ℝ → ℝ} (hg : IsInverse g f) :
    (volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (f 1) (f 2) ∧ p.2 ∈ Set.Icc 0 (g p.1)}).toReal =
      ∫ x in f 1..f 2, g x := by
  have h12 : f 1 ≤ f 2 := strictMonoOn_f.monotoneOn (Set.mem_Ici.2 zero_le_one)
    (Set.mem_Ici.2 zero_le_two) one_le_two
  rw [under_g_eq, NyushiMath.area_between (f := fun _ ↦ 0) measurable_const
    (continuous_g_max hg).measurable h12 continuous_const.integrableOn_Icc
    (continuous_g_max hg).integrableOn_Icc
    fun x _ ↦ hg.1 (Set.mem_Ici.2 (le_max_right x 0))]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le h12] at hx
  simp only [sub_zero, max_eq_left ((f_nonneg zero_le_one).trans hx.1)]

/-- 曲線 x = f(y)（y = g(x) と同じ曲線）と y 軸の間の部分（1 ≤ y ≤ 2，0 ≤ x ≤ f(y)）は，
直線 y = x で折り返すと曲線 y = f(x) (1 ≤ x ≤ 2) の下の部分になり，面積は ∫₁² f(t) dt。 -/
theorem area_left_f :
    (volume {p : ℝ × ℝ | p.2 ∈ Set.Icc 1 2 ∧ p.1 ∈ Set.Icc 0 (f p.2)}).toReal =
      ∫ t in (1 : ℝ)..2, f t := by
  have hf : ContinuousOn f (Set.Icc 1 2) :=
    continuousOn_f.mono fun t ht ↦ show (-1 : ℝ) < t by linarith [ht.1]
  rw [NyushiMath.area_between_y (f := fun _ ↦ 0) measurable_const measurable_f one_le_two
    continuous_const.integrableOn_Icc hf.integrableOn_Icc
    fun t ht ↦ f_nonneg (zero_le_one.trans ht.1)]
  simp only [sub_zero]

/-- 長方形 [0, f(2)] × [0, 2] は，長方形 [0, f(1)] × [0, 1]，曲線 y = g(x) の下の部分
（f(1) ≤ x ≤ f(2)），曲線と y 軸の間の部分（1 ≤ y ≤ 2）の3つに分かれる。 -/
theorem rectangle_eq {g : ℝ → ℝ} (hg : IsInverse g f) :
    Set.Icc 0 (f 1) ×ˢ Set.Icc 0 1 ∪
      ({p : ℝ × ℝ | p.1 ∈ Set.Icc (f 1) (f 2) ∧ p.2 ∈ Set.Icc 0 (g p.1)} ∪
        {p : ℝ × ℝ | p.2 ∈ Set.Icc 1 2 ∧ p.1 ∈ Set.Icc 0 (f p.2)}) =
      Set.Icc 0 (f 2) ×ˢ Set.Icc 0 2 := by
  have hf1 : 0 ≤ f 1 := f_nonneg zero_le_one
  have hmono {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : f s ≤ f t ↔ s ≤ t :=
    strictMonoOn_f.le_iff_le hs ht
  have h12 : f 1 ≤ f 2 := (hmono zero_le_one zero_le_two).2 one_le_two
  ext ⟨x, y⟩
  simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro (⟨⟨hx0, hx⟩, hy0, hy⟩ | ⟨⟨hx1, hx2⟩, hy0, hy⟩ | ⟨⟨hy1, hy2⟩, hx0, hx⟩)
    · exact ⟨⟨hx0, hx.trans h12⟩, hy0, hy.trans one_le_two⟩
    · have hx0 : 0 ≤ x := hf1.trans hx1
      exact ⟨⟨hx0, hx2⟩, hy0,
        (hmono hy0 zero_le_two).1 (((le_g_iff hg hx0 hy0).1 hy).trans hx2)⟩
    · have hy0 : 0 ≤ y := zero_le_one.trans hy1
      exact ⟨⟨hx0, hx.trans ((hmono hy0 zero_le_two).2 hy2)⟩, hy0, hy2⟩
  · rintro ⟨⟨hx0, hx⟩, hy0, hy⟩
    rcases le_total (f y) x with h | h
    · rcases le_total (f 1) x with h1 | h1
      · exact Or.inr (Or.inl ⟨⟨h1, hx⟩, hy0, (le_g_iff hg hx0 hy0).2 h⟩)
      · exact Or.inl ⟨⟨hx0, h1⟩, hy0, (hmono hy0 zero_le_one).1 (h.trans h1)⟩
    · rcases le_total 1 y with h1 | h1
      · exact Or.inr (Or.inr ⟨⟨h1, hy⟩, hx0, h⟩)
      · exact Or.inl ⟨⟨hx0, h.trans ((hmono hy0 zero_le_one).2 h1)⟩, hy0, h1⟩

/-- 曲線 y = g(x) の下の部分と，曲線と y 軸の間の部分の重なりは曲線 y = g(x) 上にあり，
面積は 0。 -/
theorem aedisjoint_under_left {g : ℝ → ℝ} (hg : IsInverse g f) :
    AEDisjoint volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (f 1) (f 2) ∧ p.2 ∈ Set.Icc 0 (g p.1)}
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 1 2 ∧ p.1 ∈ Set.Icc 0 (f p.2)} := by
  refine measure_mono_null ?_
    (NyushiMath.volume_graph_on (continuous_g_max hg).measurable
      (measurableSet_Icc (a := f 1) (b := f 2)))
  rintro ⟨x, y⟩ ⟨⟨hx, hy0, hy⟩, -, hx0, hxy⟩
  refine ⟨hx, ?_⟩
  simp only at hx0 hy0 hy hxy ⊢
  rw [max_eq_left hx0, ← hg.2.1 hy0, le_antisymm ((le_g_iff hg hx0 hy0).1 hy) hxy]

/-- 長方形 [0, f(1)] × [0, 1] と残りの2つの部分の重なりは，直線 x = f(1)，y = 1 上にあり，
面積は 0。 -/
theorem aedisjoint_rectangle (g : ℝ → ℝ) :
    AEDisjoint volume (Set.Icc 0 (f 1) ×ˢ Set.Icc 0 1)
      ({p : ℝ × ℝ | p.1 ∈ Set.Icc (f 1) (f 2) ∧ p.2 ∈ Set.Icc 0 (g p.1)} ∪
        {p : ℝ × ℝ | p.2 ∈ Set.Icc 1 2 ∧ p.1 ∈ Set.Icc 0 (f p.2)}) := by
  refine measure_mono_null ?_ (measure_union_null
    (NyushiMath.volume_line (a := 1) (b := 0) (Or.inl one_ne_zero) (f 1))
    (NyushiMath.volume_line (a := 0) (b := 1) (Or.inr one_ne_zero) 1))
  rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, h | h⟩
  · left
    simpa using le_antisymm hx.2 h.1.1
  · right
    simpa using le_antisymm hy.2 h.1.1

/-- 長方形の面積を3つの部分の面積の和とみて，2f(2) = f(1) + (∫ g(x) dx + ∫₁² f(t) dt)
（g の積分は f(1) ≤ x ≤ f(2)）。 -/
theorem two_mul_f_two_eq {g : ℝ → ℝ} (hg : IsInverse g f) :
    2 * f 2 = f 1 + ((∫ x in f 1..f 2, g x) + ∫ t in (1 : ℝ)..2, f t) := by
  have hrect {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
      (volume (Set.Icc 0 c ×ˢ Set.Icc 0 d)).toReal = c * d := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hd]
  have hleft : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Icc 1 2 ∧ p.1 ∈ Set.Icc 0 (f p.2)} :=
    (measurableSet_region_between_cc (f := fun _ ↦ 0) measurable_const measurable_f
      measurableSet_Icc).preimage measurable_swap
  have hunder :
      MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc (f 1) (f 2) ∧ p.2 ∈ Set.Icc 0 (g p.1)} := by
    rw [under_g_eq]
    exact measurableSet_region_between_cc (f := fun _ ↦ 0) measurable_const
      (continuous_g_max hg).measurable measurableSet_Icc
  -- 3つの部分は長方形 [0, f(2)] × [0, 2] に含まれるので，面積は有限。
  have hfin : volume (Set.Icc 0 (f 2) ×ˢ Set.Icc (0 : ℝ) 2) ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  rw [← rectangle_eq hg] at hfin
  have hfin' := measure_ne_top_of_subset Set.subset_union_right hfin
  rw [← area_under_g hg, ← area_left_f,
    ← ENNReal.toReal_add (measure_ne_top_of_subset Set.subset_union_left hfin')
      (measure_ne_top_of_subset Set.subset_union_right hfin'),
    ← measure_union₀ hleft.nullMeasurableSet (aedisjoint_under_left hg), mul_comm,
    ← hrect (f_nonneg zero_le_two) zero_le_two, ← rectangle_eq hg,
    measure_union₀ (hunder.union hleft).nullMeasurableSet (aedisjoint_rectangle g),
    ENNReal.toReal_add (measure_ne_top_of_subset Set.subset_union_left hfin) hfin',
    hrect (f_nonneg zero_le_one) zero_le_one, mul_one]

/-- (2) 別解（面積）：g(a) = 1，g(b) = 2 のとき I = ∫ₐᵇ g(x) dx = (5/2) log 3 - log 2 + 1/4。 -/
theorem part2 (g : ℝ → ℝ) (hg : IsInverse g f) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hga : g a = 1) (hgb : g b = 2) :
    ∫ x in a..b, g x = 5 / 2 * Real.log 3 - Real.log 2 + 1 / 4 := by
  have h := two_mul_f_two_eq hg
  rw [integral_f_one_two] at h
  rw [eq_log_two hg ha hga, eq_two_log_three hg hb hgb, ← f_one, ← f_two]
  linarith [f_one, f_two]

end Alt.Area

namespace Alt.InverseIntegral

/-- 逆関数の積分の公式（長方形の面積から引く）より，∫_{f(1)}^{f(2)} g(x) dx = 2f(2) - f(1) - ∫₁² f(t) dt。 -/
theorem integral_g_eq {g : ℝ → ℝ} (hg : IsInverse g f) :
    ∫ x in f 1..f 2, g x = 2 * f 2 - 1 * f 1 - ∫ t in (1 : ℝ)..2, f t := by
  have hI : Set.Icc (1 : ℝ) 2 ⊆ Set.Ici 0 := fun t ht ↦ show (0 : ℝ) ≤ t by linarith [ht.1]
  exact NyushiMath.integral_inverse (by norm_num)
    (continuousOn_f.mono fun t ht ↦ show (-1 : ℝ) < t by linarith [ht.1])
    (Or.inl (strictMonoOn_f.mono hI)) fun t ht ↦ hg.2.1 (hI ht)

/-- (2) 別解（逆関数の積分の公式）：g(a) = 1，g(b) = 2 のとき
I = ∫ₐᵇ g(x) dx = (5/2) log 3 - log 2 + 1/4。 -/
theorem part2 (g : ℝ → ℝ) (hg : IsInverse g f) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hga : g a = 1) (hgb : g b = 2) :
    ∫ x in a..b, g x = 5 / 2 * Real.log 3 - Real.log 2 + 1 / 4 := by
  rw [eq_log_two hg ha hga, eq_two_log_three hg hb hgb, ← f_one, ← f_two, integral_g_eq hg,
    integral_f_one_two, f_one, f_two]
  ring

end Alt.InverseIntegral

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem01
