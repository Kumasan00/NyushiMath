module

public import Mathlib

/-!
# 2026年度入試 理科 第1問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Science/Problem01/README.md)

(2) の方針：`sin(cos x - x) = sin(cos x) cos x - cos(cos x) sin x` で，後者の積分は 0。
`c = cos x` とおくと (1) から `c f(c) ≥ 0` かつ `c f(c) ≤ M |c|` なので
`c² - c⁴/6 ≤ c sin c ≤ M |c| + c² - c⁴/6` が成り立ち，これを `[0, 2π]` で積分する。
-/

@[expose] public section

namespace TodaiMath.Y2026.Science.Problem01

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

end TodaiMath.Y2026.Science.Problem01
