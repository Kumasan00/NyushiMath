module

public import Mathlib

/-!
# 東京大学 2026年度入試 理科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tokyo/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Tokyo.Y2026.Science.Problem01

open Real intervalIntegral

/-- f(θ) = sin θ - θ + θ³/6。 -/
noncomputable def f (θ : ℝ) : ℝ := sin θ - θ + θ ^ 3 / 6

/-- f'(θ) = cos θ - 1 + θ²/2。 -/
theorem hasDerivAt_f (θ : ℝ) : HasDerivAt f (cos θ - 1 + θ ^ 2 / 2) θ := by
  have h := ((hasDerivAt_sin θ).sub (hasDerivAt_id' θ)).add ((hasDerivAt_pow 3 θ).div_const 6)
  unfold f
  convert h using 1
  rw [show (3 : ℕ) - 1 = 2 from rfl]
  push_cast
  ring

/-- cos θ ≥ 1 - θ²/2 より f' ≥ 0 なので f は単調増加。 -/
theorem monotone_f : Monotone f :=
  monotone_of_deriv_nonneg (fun θ ↦ (hasDerivAt_f θ).differentiableAt) fun θ ↦ by
    rw [(hasDerivAt_f θ).deriv]
    linarith [one_sub_sq_div_two_le_cos (x := θ)]

/-- f は奇関数。 -/
theorem f_neg (θ : ℝ) : f (-θ) = -f θ := by
  simp only [f, sin_neg]
  ring

/-- (1) -1 ≤ θ ≤ 1 における最大値は M = sin 1 - 5/6，最小値は m = 5/6 - sin 1。 -/
theorem part1 :
    IsGreatest (f '' Set.Icc (-1) 1) (sin 1 - 5 / 6) ∧
      IsLeast (f '' Set.Icc (-1) 1) (5 / 6 - sin 1) := by
  have h1 : f 1 = sin 1 - 5 / 6 := by unfold f; ring
  have hm1 : f (-1) = 5 / 6 - sin 1 := by rw [f_neg, h1]; ring
  refine ⟨⟨⟨1, by norm_num, h1⟩, ?_⟩, ⟨⟨-1, by norm_num, hm1⟩, ?_⟩⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact h1 ▸ monotone_f hθ.2
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hm1 ▸ monotone_f hθ.1

/-- 最大値 M = sin 1 - 5/6。 -/
noncomputable abbrev M : ℝ := sin 1 - 5 / 6

/-- |c| ≤ 1 のとき 0 ≤ c f(c) ≤ M |c|（f(0) = 0 と単調性，および (1) による）。 -/
theorem mul_f_bounds {c : ℝ} (hc : |c| ≤ 1) : 0 ≤ c * f c ∧ c * f c ≤ M * |c| := by
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  have hmax : f c ≤ M := part1.1.2 ⟨c, ⟨hl, hu⟩, rfl⟩
  have hmin : 5 / 6 - sin 1 ≤ f c := part1.2.2 ⟨c, ⟨hl, hu⟩, rfl⟩
  have h0 : f 0 = 0 := by simp [f]
  rw [show M = sin 1 - 5 / 6 from rfl] at hmax ⊢
  rcases le_total 0 c with h | h
  · have hf : 0 ≤ f c := h0 ▸ monotone_f h
    rw [abs_of_nonneg h]
    exact ⟨mul_nonneg h hf, by nlinarith [mul_nonneg h (sub_nonneg.mpr hmax)]⟩
  · have hf : f c ≤ 0 := h0 ▸ monotone_f h
    rw [abs_of_nonpos h]
    refine ⟨mul_nonneg_of_nonpos_of_nonpos h hf, ?_⟩
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hmin)]

/-- c = cos x とした下からの評価：cos² x - cos⁴ x / 6 ≤ sin(cos x) cos x。 -/
theorem lower_bound (x : ℝ) : cos x ^ 2 - cos x ^ 4 / 6 ≤ sin (cos x) * cos x := by
  have h := (mul_f_bounds (abs_cos_le_one x)).1
  simp only [f] at h
  nlinarith

/-- c = cos x とした上からの評価：sin(cos x) cos x ≤ M |cos x| + cos² x - cos⁴ x / 6。 -/
theorem upper_bound (x : ℝ) :
    sin (cos x) * cos x ≤ M * |cos x| + (cos x ^ 2 - cos x ^ 4 / 6) := by
  have h := (mul_f_bounds (abs_cos_le_one x)).2
  simp only [f] at h
  nlinarith

/-- ∫₀^{2π} cos(cos x) sin x dx = 0（原始関数 -sin(cos x)）。 -/
theorem integral_cos_cos_mul_sin : ∫ x in (0 : ℝ)..2 * π, cos (cos x) * sin x = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ -sin (cos x)) (cos (cos x) * sin x) x := by
    convert ((hasDerivAt_cos x).sin).neg using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp

/-- I = ∫₀^{2π} sin(cos x) cos x dx。 -/
theorem integral_eq :
    ∫ x in (0 : ℝ)..2 * π, sin (cos x - x) = ∫ x in (0 : ℝ)..2 * π, sin (cos x) * cos x := by
  simp_rw [sin_sub]
  rw [integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_cos_cos_mul_sin, sub_zero]

/-- ∫₀^{2π} (cos² x - cos⁴ x / 6) dx = 7π/8。 -/
theorem integral_poly : ∫ x in (0 : ℝ)..2 * π, (cos x ^ 2 - cos x ^ 4 / 6) = 7 / 8 * π := by
  have h4 : ∫ x in (0 : ℝ)..2 * π, cos x ^ 4 = 3 / 4 * π := by
    have h := integral_cos_pow (a := 0) (b := 2 * π) (n := 2)
    norm_num [integral_cos_sq] at h
    linarith
  rw [integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_div, h4, integral_cos_sq]
  simp
  ring

/-- `[a, b]` 上で cos ≥ 0 なら ∫ₐᵇ |cos x| dx = sin b - sin a。 -/
theorem integral_abs_cos_of_nonneg {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, 0 ≤ cos x) :
    ∫ x in a..b, |cos x| = sin b - sin a := by
  rw [integral_congr fun x hx ↦ abs_of_nonneg (h x hx), integral_cos]

/-- `[a, b]` 上で cos ≤ 0 なら ∫ₐᵇ |cos x| dx = sin a - sin b。 -/
theorem integral_abs_cos_of_nonpos {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, cos x ≤ 0) :
    ∫ x in a..b, |cos x| = sin a - sin b := by
  rw [integral_congr fun x hx ↦ abs_of_nonpos (h x hx), integral_neg, integral_cos]
  ring

/-- ∫₀^{2π} |cos x| dx = 4。 -/
theorem integral_abs_cos : ∫ x in (0 : ℝ)..2 * π, |cos x| = 4 := by
  have hc : Continuous fun x ↦ |cos x| := by fun_prop
  have hπ := pi_pos
  rw [← integral_add_adjacent_intervals (b := π / 2) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    ← integral_add_adjacent_intervals (a := π / 2) (b := π + π / 2) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [integral_abs_cos_of_nonneg, integral_abs_cos_of_nonpos, integral_abs_cos_of_nonneg]
  · have h3 : sin (π + π / 2) = -1 := by rw [sin_add_pi_div_two, cos_pi]
    simp [h3]
    norm_num
  · intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [← cos_sub_two_pi]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact cos_nonpos_of_pi_div_two_le_of_le hx.1 hx.2
  · intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hx.2⟩

/-- (2) 7π/8 ≤ ∫₀^{2π} sin(cos x - x) dx ≤ 7π/8 + 4M（M = sin 1 - 5/6）。 -/
theorem part2 :
    7 / 8 * π ≤ ∫ x in (0 : ℝ)..2 * π, sin (cos x - x) ∧
      ∫ x in (0 : ℝ)..2 * π, sin (cos x - x) ≤ 7 / 8 * π + 4 * (sin 1 - 5 / 6) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hi {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g MeasureTheory.volume 0 (2 * π) :=
    hg.intervalIntegrable _ _
  rw [integral_eq]
  constructor
  · rw [← integral_poly]
    exact integral_mono h2π (hi (by fun_prop)) (hi (by fun_prop)) lower_bound
  · calc ∫ x in (0 : ℝ)..2 * π, sin (cos x) * cos x
        ≤ ∫ x in (0 : ℝ)..2 * π, (M * |cos x| + (cos x ^ 2 - cos x ^ 4 / 6)) :=
          integral_mono h2π (hi (by fun_prop)) (hi (by fun_prop)) upper_bound
      _ = 7 / 8 * π + 4 * (sin 1 - 5 / 6) := by
          rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
            integral_abs_cos, integral_poly]
          ring

namespace Alt.ThirdDerivative

/-- f''(θ) = θ - sin θ（f'(θ) = cos θ - 1 + θ²/2 の導関数）。 -/
theorem hasDerivAt_f' (θ : ℝ) :
    HasDerivAt (fun θ ↦ cos θ - 1 + θ ^ 2 / 2) (θ - sin θ) θ := by
  have h := ((hasDerivAt_cos θ).sub_const 1).add ((hasDerivAt_pow 2 θ).div_const 2)
  convert h using 1
  push_cast
  ring

/-- f'''(θ) = 1 - cos θ（f''(θ) = θ - sin θ の導関数）。 -/
theorem hasDerivAt_f'' (θ : ℝ) : HasDerivAt (fun θ ↦ θ - sin θ) (1 - cos θ) θ :=
  (hasDerivAt_id' θ).sub (hasDerivAt_sin θ)

/-- f'''(θ) = 1 - cos θ ≥ 0 より f'' は単調増加で，f''(0) = 0 なので θ ≥ 0 で f''(θ) ≥ 0。 -/
theorem f''_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ θ - sin θ := by
  have hmono : Monotone fun θ : ℝ ↦ θ - sin θ :=
    monotone_of_deriv_nonneg (fun θ ↦ (hasDerivAt_f'' θ).differentiableAt) fun θ ↦ by
      rw [(hasDerivAt_f'' θ).deriv]
      linarith [cos_le_one θ]
  simpa using hmono hθ

/-- θ ≥ 0 で f'' ≥ 0 より f' は単調増加で，f'(0) = 0 なので θ ≥ 0 で f'(θ) ≥ 0。 -/
theorem f'_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ cos θ - 1 + θ ^ 2 / 2 := by
  have hmono : MonotoneOn (fun θ : ℝ ↦ cos θ - 1 + θ ^ 2 / 2) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop : Continuous _).continuousOn
      (fun θ _ ↦ (hasDerivAt_f' θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ by
        rw [interior_Ici] at hθ
        rw [(hasDerivAt_f' θ).deriv]
        exact f''_nonneg (le_of_lt hθ)
  simpa using hmono Set.self_mem_Ici hθ hθ

/-- θ ≥ 0 で f' ≥ 0 より，f は θ ≥ 0 で単調増加。 -/
theorem monotoneOn_f : MonotoneOn f (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun θ _ ↦ (hasDerivAt_f θ).continuousAt.continuousWithinAt)
    (fun θ _ ↦ (hasDerivAt_f θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ by
      rw [interior_Ici] at hθ
      rw [(hasDerivAt_f θ).deriv]
      exact f'_nonneg (le_of_lt hθ)

/-- 0 ≤ θ ≤ 1 のとき，f(0) = 0 と単調性より 0 ≤ f(θ) ≤ f(1) = sin 1 - 5/6。 -/
theorem bounds_of_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ f θ ∧ f θ ≤ sin 1 - 5 / 6 := by
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = sin 1 - 5 / 6 := by unfold f; ring
  exact ⟨hf0 ▸ monotoneOn_f Set.self_mem_Ici h0 h0,
    hf1 ▸ monotoneOn_f h0 (Set.mem_Ici.mpr zero_le_one) h1⟩

/-- (1) 別解（3階導関数）：-1 ≤ θ ≤ 1 における最大値は M = sin 1 - 5/6，最小値は m = 5/6 - sin 1。 -/
theorem part1 :
    IsGreatest (f '' Set.Icc (-1) 1) (sin 1 - 5 / 6) ∧
      IsLeast (f '' Set.Icc (-1) 1) (5 / 6 - sin 1) := by
  have h1 : f 1 = sin 1 - 5 / 6 := by unfold f; ring
  have hm1 : f (-1) = 5 / 6 - sin 1 := by rw [f_neg, h1]; ring
  -- -1 ≤ θ ≤ 1 での評価：θ < 0 は奇関数であることから θ ≥ 0 に帰着する
  have hb {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
      5 / 6 - sin 1 ≤ f θ ∧ f θ ≤ sin 1 - 5 / 6 := by
    rcases le_total 0 θ with h | h
    · obtain ⟨hl, hu⟩ := bounds_of_nonneg h hθ.2
      exact ⟨by linarith, hu⟩
    · obtain ⟨hl, hu⟩ := bounds_of_nonneg (neg_nonneg.mpr h) (by linarith [hθ.1])
      rw [f_neg] at hl hu
      exact ⟨by linarith, by linarith⟩
  refine ⟨⟨⟨1, by norm_num, h1⟩, ?_⟩, ⟨⟨-1, by norm_num, hm1⟩, ?_⟩⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact (hb hθ).2
  · rintro _ ⟨θ, hθ, rfl⟩
    exact (hb hθ).1

end Alt.ThirdDerivative

namespace Alt.Symmetry

/-- h(x) = sin(cos x) cos x は h(x + π) = h(x) を満たす。 -/
theorem h_add_pi (x : ℝ) : sin (cos (x + π)) * cos (x + π) = sin (cos x) * cos x := by
  rw [cos_add_pi, sin_neg]
  ring

/-- h(x) = sin(cos x) cos x は h(π - x) = h(x) を満たす。 -/
theorem h_pi_sub (x : ℝ) : sin (cos (π - x)) * cos (π - x) = sin (cos x) * cos x := by
  rw [cos_pi_sub, sin_neg]
  ring

/-- x = t + π，x = π - s の置換により
∫₀^{2π} sin(cos x) cos x dx = 4 ∫₀^{π/2} sin(cos x) cos x dx。 -/
theorem integral_eq_four_mul :
    ∫ x in (0 : ℝ)..2 * π, sin (cos x) * cos x =
      4 * ∫ x in (0 : ℝ)..π / 2, sin (cos x) * cos x := by
  have hc : Continuous fun x ↦ sin (cos x) * cos x := by fun_prop
  have h1 : ∫ x in π..2 * π, sin (cos x) * cos x = ∫ x in (0 : ℝ)..π, sin (cos x) * cos x := by
    have h := integral_comp_add_right (fun x ↦ sin (cos x) * cos x) π (a := 0) (b := π)
    simp only [h_add_pi] at h
    rw [zero_add, ← two_mul] at h
    exact h.symm
  have h2 : ∫ x in π / 2..π, sin (cos x) * cos x =
      ∫ x in (0 : ℝ)..π / 2, sin (cos x) * cos x := by
    have h := integral_comp_sub_left (fun x ↦ sin (cos x) * cos x) π (a := 0) (b := π / 2)
    simp only [h_pi_sub] at h
    rw [sub_zero, show π - π / 2 = π / 2 by ring] at h
    exact h.symm
  rw [← integral_add_adjacent_intervals (b := π) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), h1,
    ← integral_add_adjacent_intervals (a := 0) (b := π / 2) (c := π) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), h2]
  ring

/-- 0 ≤ x ≤ π/2 のとき，0 ≤ cos x ≤ 1 なので (1) より 0 ≤ f(cos x) ≤ M で，
cos x ≥ 0 を掛けて cos² x - cos⁴ x / 6 ≤ sin(cos x) cos x ≤ M cos x + cos² x - cos⁴ x / 6。 -/
theorem bounds {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) :
    cos x ^ 2 - cos x ^ 4 / 6 ≤ sin (cos x) * cos x ∧
      sin (cos x) * cos x ≤ M * cos x + (cos x ^ 2 - cos x ^ 4 / 6) := by
  have hc0 : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩
  have hc1 : cos x ≤ 1 := cos_le_one x
  have hf0 : f 0 = 0 := by simp [f]
  have hl : 0 ≤ f (cos x) := hf0 ▸ monotone_f hc0
  have hu : f (cos x) ≤ M := part1.1.2 ⟨cos x, ⟨by linarith, hc1⟩, rfl⟩
  simp only [f] at hl hu
  constructor
  · nlinarith [mul_nonneg hc0 hl]
  · nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hu)]

/-- 半角公式より ∫₀^{π/2} cos² x dx = π/4。 -/
theorem integral_cos_sq_half : ∫ x in (0 : ℝ)..π / 2, cos x ^ 2 = π / 4 := by
  rw [integral_cos_sq]
  simp
  ring

/-- ∫₀^{π/2} cos⁴ x dx = 3π/16。 -/
theorem integral_cos_pow_four_half : ∫ x in (0 : ℝ)..π / 2, cos x ^ 4 = 3 * π / 16 := by
  have h := integral_cos_pow (a := 0) (b := π / 2) (n := 2)
  norm_num [integral_cos_sq_half] at h
  linarith

/-- ∫₀^{π/2} (cos² x - cos⁴ x / 6) dx = π/4 - (3π/16)/6 = 7π/32。 -/
theorem integral_poly_half :
    ∫ x in (0 : ℝ)..π / 2, (cos x ^ 2 - cos x ^ 4 / 6) = 7 / 32 * π := by
  rw [integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), integral_div,
    integral_cos_sq_half, integral_cos_pow_four_half]
  ring

/-- (2) 別解（対称性）：7π/8 ≤ ∫₀^{2π} sin(cos x - x) dx ≤ 7π/8 + 4M（M = sin 1 - 5/6）。 -/
theorem part2 :
    7 / 8 * π ≤ ∫ x in (0 : ℝ)..2 * π, sin (cos x - x) ∧
      ∫ x in (0 : ℝ)..2 * π, sin (cos x - x) ≤ 7 / 8 * π + 4 * (sin 1 - 5 / 6) := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have hi {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g MeasureTheory.volume 0 (π / 2) :=
    hg.intervalIntegrable _ _
  rw [integral_eq, integral_eq_four_mul]
  have hlow : 7 / 32 * π ≤ ∫ x in (0 : ℝ)..π / 2, sin (cos x) * cos x := by
    rw [← integral_poly_half]
    exact integral_mono_on hπ (hi (by fun_prop)) (hi (by fun_prop)) fun x hx ↦ (bounds hx).1
  have hup : ∫ x in (0 : ℝ)..π / 2, sin (cos x) * cos x ≤ (sin 1 - 5 / 6) + 7 / 32 * π :=
    calc ∫ x in (0 : ℝ)..π / 2, sin (cos x) * cos x
        ≤ ∫ x in (0 : ℝ)..π / 2, (M * cos x + (cos x ^ 2 - cos x ^ 4 / 6)) :=
          integral_mono_on hπ (hi (by fun_prop)) (hi (by fun_prop)) fun x hx ↦ (bounds hx).2
      _ = (sin 1 - 5 / 6) + 7 / 32 * π := by
          rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
            integral_cos, integral_poly_half]
          simp
  constructor <;> linarith

end Alt.Symmetry

end NyushiMath.Tokyo.Y2026.Science.Problem01
