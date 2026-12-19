module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 神戸大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem02

open Real Set Filter Topology

/-- 関数 f(x) = tan x - x²/2（定義域は -π/2 < x < π/2）。 -/
noncomputable def f (x : ℝ) : ℝ := tan x - x ^ 2 / 2

/-- 0 ≤ x ≤ 1 における y = f(x) の逆関数 x = g(y)：g は f による [0, 1] の像を [0, 1] に写し，
そこで f と互いに逆。 -/
def IsInverse (g : ℝ → ℝ) : Prop :=
  Set.MapsTo g (f '' Set.Icc 0 1) (Set.Icc 0 1) ∧ Set.InvOn g f (Set.Icc 0 1) (f '' Set.Icc 0 1)

/-- 0 ≤ x ≤ 1 のとき cos x > 0（1 < π/2 より）。 -/
theorem cos_pos_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_gt_three], by linarith [hx.2, pi_gt_three]⟩

/-- `cos_pos_of_mem_Icc` を `uIcc 0 1` で述べたもの。 -/
theorem cos_pos_of_mem_uIcc {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : 0 < cos x :=
  cos_pos_of_mem_Icc (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx)

/-- f を微分すると f'(x) = 1/cos²x - x。 -/
theorem hasDerivAt_f {x : ℝ} (hx : cos x ≠ 0) : HasDerivAt f (1 / cos x ^ 2 - x) x := by
  have h := (hasDerivAt_tan hx).sub ((hasDerivAt_pow 2 x).div_const 2)
  exact h.congr_deriv (by push_cast; ring)

/-- f'(x) = 1/cos²x - x = (1 - x) + tan²x。 -/
theorem one_div_cos_sq_sub_eq {x : ℝ} (hx : cos x ≠ 0) :
    1 / cos x ^ 2 - x = (1 - x) + tan x ^ 2 := by
  rw [tan_eq_sin_div_cos, div_pow]
  field_simp
  linear_combination -sin_sq_add_cos_sq x

/-- (1) 0 ≤ x ≤ 1 において f'(x) > 0。 -/
theorem part1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < deriv f x := by
  intro x hx
  have hc := (cos_pos_of_mem_Icc hx).ne'
  rw [(hasDerivAt_f hc).deriv, one_div_cos_sq_sub_eq hc]
  rcases hx.2.lt_or_eq with h | rfl
  · -- 0 ≤ x < 1 のとき 1 - x > 0，tan²x ≥ 0
    nlinarith [sq_nonneg (tan x)]
  · -- x = 1 のとき tan 1 > 0
    have : 0 < tan 1 := tan_pos_of_pos_of_lt_pi_div_two one_pos (by linarith [pi_gt_three])
    nlinarith

/-- f は 0 ≤ x ≤ 1 で連続。 -/
theorem continuousOn_f : ContinuousOn f (Icc 0 1) := fun _ hx ↦
  (hasDerivAt_f (cos_pos_of_mem_Icc hx).ne').continuousAt.continuousWithinAt

/-- (1) より f は 0 ≤ x ≤ 1 で単調増加。 -/
theorem strictMonoOn_f : StrictMonoOn f (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_f fun x hx ↦
    part1 x (interior_subset hx)

/-- f による [0, 1] の像は [f(0), f(1)]。 -/
theorem image_f : f '' Icc 0 1 = Icc (f 0) (f 1) :=
  continuousOn_f.image_Icc_of_monotoneOn zero_le_one strictMonoOn_f.monotoneOn

/-- 0 ≤ x ≤ 1 における y = f(x) の逆関数 g が存在する。 -/
theorem exists_isInverse : ∃ g, IsInverse g := by
  refine ⟨Function.invFunOn f (Icc 0 1), ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact Function.invFunOn_mem ⟨x, hx, rfl⟩
  · exact strictMonoOn_f.injOn.leftInvOn_invFunOn
  · exact (surjOn_image f _).rightInvOn_invFunOn

/-- g は f(0) ≤ y ≤ f(1) で単調増加で，その像は [0, 1]。 -/
theorem strictMonoOn_g {g : ℝ → ℝ} (hg : IsInverse g) :
    StrictMonoOn g (Icc (f 0) (f 1)) ∧ g '' Icc (f 0) (f 1) = Icc 0 1 := by
  rw [← image_f]
  refine ⟨?_, hg.2.1.image_image⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ h
  rw [hg.2.1 hx₁, hg.2.1 hx₂]
  exact (strictMonoOn_f.lt_iff_lt hx₁ hx₂).1 h

/-- g は f(0) ≤ y ≤ f(1) で連続（単調増加で，像が区間 [0, 1] だから）。 -/
theorem continuousOn_g {g : ℝ → ℝ} (hg : IsInverse g) : ContinuousOn g (Icc (f 0) (f 1)) := by
  obtain ⟨hmono, himage⟩ := strictMonoOn_g hg
  have : OrdConnected (g '' Icc (f 0) (f 1)) := himage ▸ ordConnected_Icc
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp (hmono.orderIso g _).continuous

/-- 逆関数の微分：f(0) < y < f(1) のとき g'(y) = 1/f'(g(y))。 -/
theorem hasDerivAt_g {g : ℝ → ℝ} (hg : IsInverse g) {y : ℝ} (hy : y ∈ Ioo (f 0) (f 1)) :
    HasDerivAt g (1 / cos (g y) ^ 2 - g y)⁻¹ y := by
  have hT : Icc (f 0) (f 1) ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
  have hgy : g y ∈ Icc 0 1 := hg.1 (image_f ▸ Ioo_subset_Icc_self hy)
  have hc := (cos_pos_of_mem_Icc hgy).ne'
  have hpos := part1 _ hgy
  rw [(hasDerivAt_f hc).deriv] at hpos
  refine HasDerivAt.of_local_left_inverse ((continuousOn_g hg).continuousAt hT)
    (hasDerivAt_f hc) hpos.ne' ?_
  filter_upwards [hT] with z hz
  exact hg.2.2 (image_f ▸ hz)

/-- f''(x) = 2 sin x / cos³x - 1。 -/
theorem hasDerivAt_deriv_f {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt (fun x ↦ 1 / cos x ^ 2 - x) (2 * sin x / cos x ^ 3 - 1) x := by
  have h := (((hasDerivAt_cos x).pow 2).inv (pow_ne_zero 2 hx)).sub (hasDerivAt_id x)
  convert h using 1
  · funext y
    simp [one_div]
  · simp only [Pi.pow_apply]
    field_simp
    ring

/-- f'(π/4) = 1/cos²(π/4) - π/4 = 2 - π/4 = (8 - π)/4。 -/
theorem deriv_f_pi_div_four : 1 / cos (π / 4) ^ 2 - π / 4 = (8 - π) / 4 := by
  rw [cos_pi_div_four, div_pow, sq_sqrt zero_le_two]
  ring

/-- f''(π/4) = 2 sin(π/4) / cos³(π/4) - 1 = 3。 -/
theorem deriv2_f_pi_div_four : 2 * sin (π / 4) / cos (π / 4) ^ 3 - 1 = 3 := by
  rw [cos_pi_div_four, sin_pi_div_four, pow_succ, div_pow, sq_sqrt zero_le_two]
  field_simp
  ring

/-- (2) a = f(π/4) で，g'(a) = 4/(8 - π)，g''(a) = -192/(8 - π)³。 -/
theorem part2 (g : ℝ → ℝ) (hg : IsInverse g) :
    HasDerivAt g (4 / (8 - π)) (f (π / 4)) ∧
      HasDerivAt (deriv g) (-192 / (8 - π) ^ 3) (f (π / 4)) := by
  have hmem : π / 4 ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by linarith [pi_lt_four]⟩
  have hga : g (f (π / 4)) = π / 4 := hg.2.1 hmem
  have ha : f (π / 4) ∈ Ioo (f 0) (f 1) :=
    ⟨strictMonoOn_f ⟨le_rfl, zero_le_one⟩ hmem (by positivity),
      strictMonoOn_f hmem ⟨zero_le_one, le_rfl⟩ (by linarith [pi_lt_four])⟩
  have hc : cos (π / 4) ≠ 0 := by rw [cos_pi_div_four]; positivity
  have h8 : 8 - π ≠ 0 := by linarith [pi_lt_four]
  have hf1 := deriv_f_pi_div_four
  have hf2 := deriv2_f_pi_div_four
  have hd1 := hasDerivAt_g hg ha
  rw [hga, hf1] at hd1
  refine ⟨hd1.congr_deriv (by field_simp), ?_⟩
  -- g'' の存在も示す必要があるので，f(π/4) の近くで g'(y) = 1/f'(g(y)) となることから
  -- y ↦ 1/f'(g(y)) を微分して求める（x = g(f(x)) を2回微分するのと同じ値になる）
  have hev : deriv g =ᶠ[𝓝 (f (π / 4))] fun y ↦ (1 / cos (g y) ^ 2 - g y)⁻¹ := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with y hy
    exact (hasDerivAt_g hg hy).deriv
  have hc' : cos (g (f (π / 4))) ≠ 0 := by rw [hga]; exact hc
  have hd2 := ((hasDerivAt_deriv_f hc').comp (f (π / 4)) (hasDerivAt_g hg ha)).inv
    (show 1 / cos (g (f (π / 4))) ^ 2 - g (f (π / 4)) ≠ 0 by rw [hga, hf1]; positivity)
  simp only [Function.comp_apply, hga, hf1, hf2] at hd2
  refine (hd2.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp
  ring

/-- tan x は 0 ≤ x ≤ 1 で連続。 -/
theorem continuousOn_tan_uIcc : ContinuousOn tan (uIcc 0 1) := fun _ hx ↦
  (continuousAt_tan.2 (cos_pos_of_mem_uIcc hx).ne').continuousWithinAt

/-- ∫_0^1 tan x dx = [-log(cos x)]_0^1 = -log(cos 1)。 -/
theorem integral_tan_zero_one : ∫ x in (0 : ℝ)..1, tan x = -log (cos 1) := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ -log (cos x)) (tan x) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have := ((hasDerivAt_cos x).log (cos_pos_of_mem_Icc hx).ne').neg
    convert this using 1
    rw [tan_eq_sin_div_cos]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h continuousOn_tan_uIcc.intervalIntegrable]
  simp

/-- 部分積分：∫_0^1 x/cos²x dx = [x tan x]_0^1 - ∫_0^1 tan x dx = tan 1 + log(cos 1)。 -/
theorem integral_mul_one_div_cos_sq :
    ∫ x in (0 : ℝ)..1, x * (1 / cos x ^ 2) = tan 1 + log (cos 1) := by
  have hc {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : cos x ≠ 0 :=
    (cos_pos_of_mem_uIcc hx).ne'
  have hv : ContinuousOn (fun x ↦ 1 / cos x ^ 2) (uIcc 0 1) :=
    continuousOn_const.div (continuous_cos.pow 2).continuousOn fun x hx ↦ pow_ne_zero 2 (hc hx)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun x ↦ x)
    (fun x _ ↦ hasDerivAt_id' x) (fun x hx ↦ hasDerivAt_tan (hc hx)) intervalIntegrable_const
    hv.intervalIntegrable
  simp only [h, one_mul, integral_tan_zero_one, tan_zero, mul_zero, sub_zero]
  ring

/-- 置換積分（y = f(x)）：∫_{f(0)}^{f(1)} g(y) dy = ∫_0^1 g(f(x)) f'(x) dx = ∫_0^1 x(1/cos²x - x) dx。 -/
theorem integral_g {g : ℝ → ℝ} (hg : IsInverse g) :
    ∫ y in f 0..f 1, g y = ∫ x in (0 : ℝ)..1, x * (1 / cos x ^ 2 - x) := by
  have hc {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) : cos x ≠ 0 :=
    (cos_pos_of_mem_uIcc hx).ne'
  have hd' : ContinuousOn (fun x ↦ 1 / cos x ^ 2 - x) (uIcc 0 1) :=
    (continuousOn_const.div (continuous_cos.pow 2).continuousOn
      fun x hx ↦ pow_ne_zero 2 (hc hx)).sub continuousOn_id
  have hgc : ContinuousOn g (f '' uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, image_f]
    exact continuousOn_g hg
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun x hx ↦ hasDerivAt_f (hc hx)) hd' hgc]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Function.comp_apply, hg.2.1 (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hx)]

/-- (3) ∫_{f(0)}^{f(1)} g(y) dy = tan 1 + log(cos 1) - 1/3。 -/
theorem part3 (g : ℝ → ℝ) (hg : IsInverse g) :
    ∫ y in f 0..f 1, g y = tan 1 + log (cos 1) - 1 / 3 := by
  have hc : ContinuousOn (fun x ↦ x * (1 / cos x ^ 2)) (uIcc 0 1) :=
    continuousOn_id.mul (continuousOn_const.div (continuous_cos.pow 2).continuousOn
      fun x hx ↦ pow_ne_zero 2 (cos_pos_of_mem_uIcc hx).ne')
  have h : ∫ x in (0 : ℝ)..1, x * (1 / cos x ^ 2 - x) =
      ∫ x in (0 : ℝ)..1, (x * (1 / cos x ^ 2) - x ^ 2) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [integral_g hg, h, intervalIntegral.integral_sub hc.intervalIntegrable
    ((continuous_pow 2).intervalIntegrable 0 1), integral_mul_one_div_cos_sq, integral_pow]
  norm_num

namespace Alt.InverseIntegral

/-- ∫_0^1 f(x) dx = -log(cos 1) - 1/6。 -/
theorem integral_f : ∫ x in (0 : ℝ)..1, f x = -log (cos 1) - 1 / 6 := by
  unfold f
  rw [intervalIntegral.integral_sub continuousOn_tan_uIcc.intervalIntegrable
    (((continuous_pow 2).div_const 2).intervalIntegrable 0 1), integral_tan_zero_one,
    intervalIntegral.integral_div, integral_pow]
  norm_num

/-- (3) 別解（逆関数の積分）：∫_{f(0)}^{f(1)} g(y) dy = 1·f(1) - 0·f(0) - ∫_0^1 f(x) dx
（長方形から y = f(x) の下側の面積を引く）= tan 1 + log(cos 1) - 1/3。 -/
theorem part3 (g : ℝ → ℝ) (hg : IsInverse g) :
    ∫ y in f 0..f 1, g y = tan 1 + log (cos 1) - 1 / 3 := by
  rw [NyushiMath.integral_inverse zero_le_one continuousOn_f (.inl strictMonoOn_f)
    fun x hx ↦ hg.2.1 hx, integral_f]
  unfold f
  ring

end Alt.InverseIntegral

end NyushiMath.Kobe.Y2026.LateScience.Problem02
