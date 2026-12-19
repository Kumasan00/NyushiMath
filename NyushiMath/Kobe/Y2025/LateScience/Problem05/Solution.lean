module

public import Mathlib

/-!
# 神戸大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem05

open Real

/-- 条件：0 ≤ x ≤ π/2 を満たすすべての x について ax² ≤ 1 - cos x ≤ bx² が成り立つ。 -/
def Holds (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 (π / 2), a * x ^ 2 ≤ 1 - cos x ∧ 1 - cos x ≤ b * x ^ 2

/-- 0 < x < π/2 のとき，g'(x) = x cos x - sin x < 0（g''(x) = -x sin x < 0 で g'(0) = 0）。 -/
theorem mul_cos_sub_sin_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) : x * cos x - sin x < 0 := by
  have hanti : StrictAntiOn (fun t ↦ t * cos t - sin t) (Set.Icc 0 (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun t ↦ t * cos t - sin t) (-(t * sin t)) t := by
      have := ((hasDerivAt_id' t).mul (hasDerivAt_cos t)).sub (hasDerivAt_sin t)
      convert this using 1
      ring
    rw [hd.deriv, neg_lt_zero]
    exact mul_pos ht.1 (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos]))
  have := hanti ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hx.1.le, hx.2⟩ hx.1
  simpa using this

/-- 0 < x ≤ π/2 のとき，g(x) = x sin x + 2 cos x - 2 < 0（g'(x) < 0 で g(0) = 0）。 -/
theorem mul_sin_add_two_mul_cos_sub_two_neg {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) :
    x * sin x + 2 * cos x - 2 < 0 := by
  have hanti : StrictAntiOn (fun t ↦ t * sin t + 2 * cos t - 2) (Set.Icc 0 (π / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun t ↦ t * sin t + 2 * cos t - 2) (t * cos t - sin t) t := by
      have := (((hasDerivAt_id' t).mul (hasDerivAt_sin t)).add
        ((hasDerivAt_cos t).const_mul 2)).sub_const 2
      convert this using 1
      ring
    rw [hd.deriv]
    exact mul_cos_sub_sin_neg ⟨ht.1, ht.2.le⟩
  have := hanti ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hx.1.le, hx.2⟩ hx.1
  simpa using this

/-- f(x) = (1 - cos x)/x² は 0 < x ≤ π/2 で単調減少（f'(x) = g(x)/x³ < 0）。 -/
theorem strictAntiOn_one_sub_cos_div_sq :
    StrictAntiOn (fun x ↦ (1 - cos x) / x ^ 2) (Set.Ioc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) ?_ fun x hx ↦ ?_
  · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ pow_ne_zero 2 hx.1.ne'
  rw [interior_Ioc] at hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hd : HasDerivAt (fun x ↦ (1 - cos x) / x ^ 2)
      ((x * sin x + 2 * cos x - 2) / x ^ 3) x := by
    have := ((hasDerivAt_cos x).const_sub 1).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx0)
    convert this using 1
    field_simp
    ring
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (mul_sin_add_two_mul_cos_sub_two_neg ⟨hx.1, hx.2.le⟩)
    (pow_pos hx.1 3)

/-- x → +0 のとき (1 - cos x)/x² = (sin x / x)² · 1/(1 + cos x) → 1/2。 -/
theorem tendsto_one_sub_cos_div_sq :
    Filter.Tendsto (fun x ↦ (1 - cos x) / x ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
  have hsin : Filter.Tendsto (fun x : ℝ ↦ sin x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_sin_div_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun x hx ↦ ne_of_gt hx)
  have hcos : Filter.Tendsto (fun x : ℝ ↦ 1 / (1 + cos x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 / (1 + cos 0))) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 + cos x) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 + cos 0)) :=
      ((continuous_const.add continuous_cos).tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div h1 (by norm_num)
  have hlim := (hsin.pow 2).mul hcos
  rw [cos_zero] at hlim
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 2 by linarith [pi_pos])] with x hx
  have hx0 : x ≠ 0 := hx.1.ne'
  have hc : 1 + cos x ≠ 0 := by
    have := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
    linarith
  field_simp
  nlinarith [sin_sq_add_cos_sq x]

/-- 0 < x ≤ π/2 のとき 4/π² ≤ (1 - cos x)/x² < 1/2。 -/
theorem one_sub_cos_div_sq_mem {x : ℝ} (hx : x ∈ Set.Ioc 0 (π / 2)) :
    4 / π ^ 2 ≤ (1 - cos x) / x ^ 2 ∧ (1 - cos x) / x ^ 2 < 1 / 2 := by
  have hpi : (0 : ℝ) < π / 2 := by linarith [pi_pos]
  have hend : (1 - cos (π / 2)) / (π / 2) ^ 2 = 4 / π ^ 2 := by
    rw [cos_pi_div_two]
    field_simp
    ring
  constructor
  · rw [← hend]
    exact strictAntiOn_one_sub_cos_div_sq.antitoneOn hx ⟨hpi, le_rfl⟩ hx.2
  · -- f(x) < f(x/2) ≤ lim_{t→+0} f(t) = 1/2
    have hx2 : x / 2 ∈ Set.Ioc 0 (π / 2) := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
    have hlt := strictAntiOn_one_sub_cos_div_sq hx2 hx (by linarith [hx.1])
    refine hlt.trans_le (ge_of_tendsto tendsto_one_sub_cos_div_sq ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x / 2 by linarith [hx.1])] with t ht
    exact strictAntiOn_one_sub_cos_div_sq.antitoneOn ⟨ht.1, by linarith [ht.2, hx2.2]⟩ hx2
      ht.2.le

/-- 条件を満たす組 (a, b) について，a の最大値は 4/π²，b の最小値は 1/2。 -/
theorem main :
    IsGreatest {a | ∃ b, Holds a b} (4 / π ^ 2) ∧ IsLeast {b | ∃ a, Holds a b} (1 / 2) := by
  have hpi : (0 : ℝ) < π / 2 := by linarith [pi_pos]
  -- 4/π² ≤ f(x) ≤ 1/2 から，(a, b) = (4/π², 1/2) は条件を満たす
  have hholds : Holds (4 / π ^ 2) (1 / 2) := by
    intro x hx
    rcases hx.1.eq_or_lt with h0 | h0
    · subst h0
      simp
    · have hx2 : 0 < x ^ 2 := by positivity
      obtain ⟨h₁, h₂⟩ := one_sub_cos_div_sq_mem ⟨h0, hx.2⟩
      exact ⟨(le_div_iff₀ hx2).1 h₁, ((div_lt_iff₀ hx2).1 h₂).le⟩
  refine ⟨⟨⟨1 / 2, hholds⟩, ?_⟩, ⟨⟨4 / π ^ 2, hholds⟩, ?_⟩⟩
  · -- x = π/2 とすると a(π/2)² ≤ 1
    rintro a ⟨b, h⟩
    have := (h (π / 2) ⟨hpi.le, le_rfl⟩).1
    rw [cos_pi_div_two, sub_zero] at this
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · -- 0 < x ≤ π/2 で f(x) ≤ b だから，x → +0 として 1/2 ≤ b
    rintro b ⟨a, h⟩
    refine le_of_tendsto tendsto_one_sub_cos_div_sq ?_
    filter_upwards [Ioo_mem_nhdsGT hpi] with x hx
    have hx2 : 0 < x ^ 2 := pow_pos hx.1 2
    exact (div_le_iff₀ hx2).2 (h x ⟨hx.1.le, hx.2.le⟩).2

namespace Alt.HalfAngle

/-- 半角の公式：1 - cos x = 2 sin²(x/2)。 -/
theorem one_sub_cos_eq (x : ℝ) : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
  have h := cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  rw [h]
  nlinarith [sin_sq_add_cos_sq (x / 2)]

/-- sin は 0 ≤ y ≤ π で上に凸なので，0 ≤ y ≤ π/4 では原点と (π/4, √2/2) を結ぶ弦より上にあり，
(2√2/π) y ≤ sin y。 -/
theorem mul_le_sin {y : ℝ} (hy : y ∈ Set.Icc 0 (π / 4)) : 2 * √2 / π * y ≤ sin y := by
  have hpi := pi_pos
  have ha : 0 ≤ 1 - 4 * y / π := by rw [sub_nonneg, div_le_one hpi]; linarith [hy.2]
  have hb : 0 ≤ 4 * y / π := by have := hy.1; positivity
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, hpi.le⟩)
    (show π / 4 ∈ Set.Icc 0 π from ⟨by positivity, by linarith⟩) ha hb (by ring)
  have hy' : (1 - 4 * y / π) * 0 + 4 * y / π * (π / 4) = y := by field_simp; ring
  simp only [smul_eq_mul, sin_zero, sin_pi_div_four] at h
  rw [hy'] at h
  calc 2 * √2 / π * y = (1 - 4 * y / π) * 0 + 4 * y / π * (√2 / 2) := by field_simp; ring
    _ ≤ sin y := h

/-- 0 ≤ x ≤ π/2 のとき，sin(x/2) ≥ (√2/π) x から 1 - cos x = 2 sin²(x/2) ≥ 4x²/π²。 -/
theorem le_one_sub_cos {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) : 4 / π ^ 2 * x ^ 2 ≤ 1 - cos x := by
  have hpi := pi_pos
  have h := mul_le_sin (y := x / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : 0 ≤ 2 * √2 / π * (x / 2) := by have := hx.1; positivity
  rw [one_sub_cos_eq]
  calc 4 / π ^ 2 * x ^ 2 = 2 * (2 * √2 / π * (x / 2)) ^ 2 := by
        rw [mul_pow, div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
        ring
    _ ≤ 2 * sin (x / 2) ^ 2 := by gcongr

/-- 0 ≤ x のとき，0 ≤ sin(x/2) ≤ x/2 から 1 - cos x = 2 sin²(x/2) ≤ x²/2（0 ≤ x ≤ π/2 で使う）。 -/
theorem one_sub_cos_le {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) : 1 - cos x ≤ 1 / 2 * x ^ 2 := by
  have hpi := pi_pos
  have h₁ : 0 ≤ sin (x / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2])
  have h₂ : sin (x / 2) ≤ x / 2 := sin_le (by linarith [hx.1])
  rw [one_sub_cos_eq]
  nlinarith [mul_le_mul h₂ h₂ h₁ (by linarith [hx.1])]

/-- 別解（半角の公式と正弦の凹性）：条件を満たす組 (a, b) について，a の最大値は 4/π²，
b の最小値は 1/2。 -/
theorem main :
    IsGreatest {a | ∃ b, Holds a b} (4 / π ^ 2) ∧ IsLeast {b | ∃ a, Holds a b} (1 / 2) := by
  have hpi : (0 : ℝ) < π / 2 := by linarith [pi_pos]
  have hholds : Holds (4 / π ^ 2) (1 / 2) := fun x hx ↦ ⟨le_one_sub_cos hx, one_sub_cos_le hx⟩
  refine ⟨⟨⟨1 / 2, hholds⟩, ?_⟩, ⟨⟨4 / π ^ 2, hholds⟩, ?_⟩⟩
  · -- x = π/2 とすると a(π/2)² ≤ 1
    rintro a ⟨b, h⟩
    have := (h (π / 2) ⟨hpi.le, le_rfl⟩).1
    rw [cos_pi_div_two, sub_zero] at this
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · -- 0 < x ≤ π/2 で (1 - cos x)/x² ≤ b だから，x → +0 として 1/2 ≤ b
    rintro b ⟨a, h⟩
    refine le_of_tendsto tendsto_one_sub_cos_div_sq ?_
    filter_upwards [Ioo_mem_nhdsGT hpi] with x hx
    exact (div_le_iff₀ (pow_pos hx.1 2)).2 (h x ⟨hx.1.le, hx.2.le⟩).2

end Alt.HalfAngle

end NyushiMath.Kobe.Y2025.LateScience.Problem05
