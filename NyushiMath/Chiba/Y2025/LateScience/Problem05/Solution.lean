module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem05

open Real
open Set

/-- x cos x の導関数は cos x - x sin x。 -/
theorem hasDerivAt_mul_cos (x : ℝ) :
    HasDerivAt (fun x ↦ x * cos x) (cos x - x * sin x) x := by
  convert (hasDerivAt_id' x).mul (hasDerivAt_cos x) using 1
  ring

/-- 2nπ ≤ x ≤ (2n + 1/2)π の範囲で，(x cos x)' = cos x - x sin x は狭義単調減少
（cos x は減少し，x sin x は増加する）。 -/
theorem strictAntiOn_cos_sub_mul_sin (n : ℕ) :
    StrictAntiOn (fun x ↦ cos x - x * sin x) (Icc (2 * n * π) ((2 * n + 1 / 2) * π)) := by
  intro x hx y hy hxy
  simp only
  have hpi := pi_pos
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [← cos_sub_nat_mul_two_pi x n, ← cos_sub_nat_mul_two_pi y n,
    ← sin_sub_nat_mul_two_pi x n, ← sin_sub_nat_mul_two_pi y n]
  have hcos : cos (y - n * (2 * π)) < cos (x - n * (2 * π)) :=
    strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsin : sin (x - n * (2 * π)) ≤ sin (y - n * (2 * π)) :=
    (strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)).le
  have hsx : 0 ≤ sin (x - n * (2 * π)) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hx0 : 0 ≤ x := le_trans (by positivity) hx1
  have := mul_le_mul hxy.le hsin hsx (by linarith)
  linarith

/-- x cos x は 2nπ ≤ x ≤ (2n + 1/2)π で上に凸（導関数が狭義単調減少）。 -/
theorem strictConcaveOn_mul_cos (n : ℕ) :
    StrictConcaveOn ℝ (Icc (2 * n * π) ((2 * n + 1 / 2) * π)) (fun x ↦ x * cos x) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) (by fun_prop)
  have : deriv (fun x ↦ x * cos x) = fun x ↦ cos x - x * sin x :=
    funext fun x ↦ (hasDerivAt_mul_cos x).deriv
  rw [this]
  exact (strictAntiOn_cos_sub_mul_sin n).mono interior_subset

/-- x = 2nπ で x cos x = 2nπ。 -/
theorem mul_cos_two_mul_pi (n : ℕ) : 2 * n * π * cos (2 * n * π) = 2 * n * π := by
  rw [show 2 * (n : ℝ) * π = n * (2 * π) by ring, cos_nat_mul_two_pi, mul_one]

/-- 上に凸な関数 f が区間 [p, q] の左端で f(p) > c ならば，f(x) = c となる x は [p, q] に
高々1つ。 -/
theorem eq_of_strictConcaveOn {f : ℝ → ℝ} {p q c x y : ℝ} (hf : StrictConcaveOn ℝ (Icc p q) f)
    (hp : c < f p) (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hfx : f x = c) (hfy : f y = c) :
    x = y := by
  have key : ∀ x y, x ∈ Icc p q → y ∈ Icc p q → f x = c → f y = c → ¬ x < y := by
    intro x y hx hy hfx hfy hxy
    have hpx : p < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
    have := hf.lt_on_openSegment ⟨le_rfl, hx.1.trans hx.2⟩ hy (by linarith)
      (by rw [openSegment_eq_Ioo (by linarith)]; exact ⟨hpx, hxy⟩)
    rw [hfx, hfy, min_eq_right hp.le] at this
    exact lt_irrefl _ this
  rcases lt_trichotomy x y with h | h | h
  · exact absurd h (key x y hx hy hfx hfy)
  · exact h
  · exact absurd h (key y x hy hx hfy hfx)

/-- (1) n を自然数，a > 1/(2nπ) とするとき，2nπ < x < (2n + 1/2)π と a cos x = 1/x を
ともに満たす実数 x はただ一つ存在する。 -/
theorem part1 {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 1 / (2 * n * π) < a) :
    ∃! x : ℝ, (2 * n * π < x ∧ x < (2 * n + 1 / 2) * π) ∧ a * cos x = 1 / x := by
  have hpi := pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n : 0 < 2 * n * π := by positivity
  have ha0 : 0 < a := lt_trans (by positivity) ha
  have hc : 1 / a < 2 * n * π := by
    rw [div_lt_iff₀ ha0]
    rw [div_lt_iff₀ h2n] at ha
    linarith
  -- x > 0 のとき，a cos x = 1/x は x cos x = 1/a と同値
  have hiff : ∀ x, 0 < x → (a * cos x = 1 / x ↔ x * cos x = 1 / a) := by
    intro x hx
    rw [eq_div_iff hx.ne', eq_div_iff ha0.ne']
    constructor <;> intro h <;> linarith
  have hk0 := mul_cos_two_mul_pi n
  have hk1 : (2 * n + 1 / 2) * π * cos ((2 * n + 1 / 2) * π) = 0 := by
    rw [show (2 * (n : ℝ) + 1 / 2) * π = π / 2 + n * (2 * π) by ring, cos_add_nat_mul_two_pi,
      cos_pi_div_two, mul_zero]
  have hle : 2 * n * π ≤ (2 * n + 1 / 2) * π := by nlinarith
  -- 中間値の定理で存在
  have hmem : 1 / a ∈ Icc ((fun x ↦ x * cos x) ((2 * n + 1 / 2) * π))
      ((fun x ↦ x * cos x) (2 * n * π)) :=
    ⟨by simp only [hk1]; positivity, by simp only [hk0]; exact hc.le⟩
  obtain ⟨x, hx, hkx⟩ := intermediate_value_Icc' hle (f := fun x ↦ x * cos x) (by fun_prop) hmem
  simp only at hkx
  have hx1 : 2 * n * π < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have hx2 : x < (2 * n + 1 / 2) * π := lt_of_le_of_ne hx.2 (by
    rintro rfl
    have := one_div_pos.2 ha0
    linarith)
  refine ⟨x, ⟨⟨hx1, hx2⟩, (hiff x (by linarith)).2 hkx⟩, ?_⟩
  -- x cos x は上に凸なので一意
  rintro y ⟨⟨hy1, hy2⟩, hy⟩
  exact eq_of_strictConcaveOn (strictConcaveOn_mul_cos n) (by simp only [hk0]; exact hc)
    ⟨hy1.le, hy2.le⟩ hx ((hiff y (by linarith)).1 hy) hkx

/-- (1) の解 t₀ の左右で t cos t と c の大小が入れ替わる：c < 2nπ，t₀ cos t₀ = c のとき，
2nπ ≤ t < t₀ で t cos t > c，t₀ < t ≤ (2n + 1/2)π で t cos t < c（t cos t は上に凸）。 -/
theorem mul_cos_lt_and_gt {n : ℕ} {c t₀ : ℝ} (hc : c < 2 * n * π)
    (ht₀ : t₀ ∈ Ioo (2 * n * π) ((2 * n + 1 / 2) * π)) (h₀ : t₀ * cos t₀ = c) :
    (∀ t ∈ Ico (2 * n * π) t₀, c < t * cos t) ∧
      ∀ t ∈ Ioc t₀ ((2 * n + 1 / 2) * π), t * cos t < c := by
  have hf := strictConcaveOn_mul_cos n
  have hk0 := mul_cos_two_mul_pi n
  have hp : 2 * n * π ∈ Icc (2 * n * π) ((2 * n + 1 / 2) * π) :=
    ⟨le_rfl, ht₀.1.le.trans ht₀.2.le⟩
  have ht₀' : t₀ ∈ Icc (2 * n * π) ((2 * n + 1 / 2) * π) := ⟨ht₀.1.le, ht₀.2.le⟩
  constructor
  · rintro t ⟨ht₁, ht₂⟩
    rcases ht₁.eq_or_lt with rfl | ht₁
    · linarith
    have := hf.lt_on_openSegment hp ht₀' ht₀.1.ne
      (by rw [openSegment_eq_Ioo ht₀.1]; exact ⟨ht₁, ht₂⟩)
    simp only [hk0, h₀, min_eq_right hc.le] at this
    exact this
  · rintro t ⟨ht₁, ht₂⟩
    by_contra h
    push Not at h
    have := hf.lt_on_openSegment hp ⟨by linarith [ht₀.1], ht₂⟩ (by linarith [ht₀.1])
      (by rw [openSegment_eq_Ioo (by linarith [ht₀.1])]; exact ⟨ht₀.1, ht₁⟩)
    simp only [hk0, h₀] at this
    exact absurd this (not_lt.2 (le_min hc.le h))

/-- log 2025 > 1（2025 > e）。 -/
theorem one_lt_log_2025 : 1 < log 2025 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have := exp_one_lt_d9
  norm_num at this ⊢
  linarith

/-- sin(πx/2) は周期 4 をもつ。 -/
theorem sin_sub_four_mul (x : ℝ) (k : ℕ) : sin (π / 2 * (x - 4 * k)) = sin (π / 2 * x) := by
  rw [show π / 2 * (x - 4 * k) = π / 2 * x - k * (2 * π) by ring, sin_sub_nat_mul_two_pi]

/-- x = 4k で sin(πx/2) = 0。 -/
theorem sin_four_mul (k : ℕ) : sin (π / 2 * (4 * k)) = 0 := by
  rw [show π / 2 * (4 * k) = (2 * k : ℕ) * π by push_cast; ring, sin_nat_mul_pi]

/-- x = 4k + 1 で sin(πx/2) = 1。 -/
theorem sin_four_mul_add_one (k : ℕ) : sin (π / 2 * (4 * k + 1)) = 1 := by
  rw [show π / 2 * (4 * k + 1) = π / 2 + k * (2 * π) by ring, sin_add_nat_mul_two_pi,
    sin_pi_div_two]

/-- x = 4k + 2 で sin(πx/2) = 0。 -/
theorem sin_four_mul_add_two (k : ℕ) : sin (π / 2 * (4 * k + 2)) = 0 := by
  rw [show π / 2 * (4 * k + 2) = (2 * k + 1 : ℕ) * π by push_cast; ring, sin_nat_mul_pi]

/-- 正の解 x は 1 ≤ x ≤ 2025 を満たす（0 < x < 1 では sin(πx/2) > 0 > log₂₀₂₅ x，
x > 2025 では log₂₀₂₅ x > 1 ≥ sin(πx/2)）。 -/
theorem one_le_and_le_of_eq {x : ℝ} (hx : 0 < x) (h : sin (π / 2 * x) = logb 2025 x) :
    1 ≤ x ∧ x ≤ 2025 := by
  have hpi := pi_pos
  constructor
  · by_contra h1
    push Not at h1
    have h2 : 0 < sin (π / 2 * x) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [mul_pos hpi (sub_pos.2 h1)])
    have h3 : logb 2025 x < 0 := logb_neg (by norm_num) hx h1
    linarith
  · by_contra h1
    push Not at h1
    have h2 : 1 < logb 2025 x := by
      rw [← logb_self_eq_one (b := 2025) (by norm_num)]
      exact logb_lt_logb (by norm_num) (by norm_num) h1
    linarith [sin_le_one (π / 2 * x)]

/-- 正の解 x は，ある自然数 k について 4k ≤ x < 4k + 2 を満たす（4k + 2 ≤ x < 4k + 4 では
sin(πx/2) ≤ 0 < log₂₀₂₅ x）。 -/
theorem exists_mem_Ico_of_eq {x : ℝ} (hx : 0 < x) (h : sin (π / 2 * x) = logb 2025 x) :
    ∃ k : ℕ, 4 * (k : ℝ) ≤ x ∧ x < 4 * k + 2 := by
  have hpi := pi_pos
  have hk1 : (⌊x / 4⌋₊ : ℝ) ≤ x / 4 := Nat.floor_le (by positivity)
  have hk2 : x / 4 < ⌊x / 4⌋₊ + 1 := Nat.lt_floor_add_one _
  have hk0 : (0 : ℝ) ≤ ⌊x / 4⌋₊ := Nat.cast_nonneg _
  refine ⟨⌊x / 4⌋₊, by linarith, ?_⟩
  by_contra h2
  push Not at h2
  have h3 : 0 ≤ sin (π / 2 * (x - 4 * ⌊x / 4⌋₊) - π) :=
    sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ x - 4 * ⌊x / 4⌋₊ - 2)])
      (by nlinarith [mul_nonneg hpi.le (by linarith : (0 : ℝ) ≤ 4 * ⌊x / 4⌋₊ + 4 - x)])
  rw [sin_sub_pi, sin_sub_four_mul] at h3
  have h4 : 0 < logb 2025 x := logb_pos (by norm_num) (by linarith)
  linarith

/-- f(x) = sin(πx/2) - log₂₀₂₅ x は x > 0 で連続。 -/
theorem continuousOn_sin_sub_logb {s : Set ℝ} (hs : ∀ x ∈ s, 0 < x) :
    ContinuousOn (fun x ↦ sin (π / 2 * x) - logb 2025 x) s :=
  (by fun_prop : Continuous fun x ↦ sin (π / 2 * x)).continuousOn.sub
    (continuousOn_logb.mono fun x hx ↦ (hs x hx).ne')

/-- f(x) = sin(πx/2) - log₂₀₂₅ x の導関数は (π/2) cos(πx/2) - 1/(x log 2025)。 -/
theorem hasDerivAt_sin_sub_logb {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x ↦ sin (π / 2 * x) - logb 2025 x)
      (π / 2 * cos (π / 2 * x) - 1 / (x * log 2025)) x := by
  have h1 : HasDerivAt (fun x ↦ sin (π / 2 * x)) (cos (π / 2 * x) * (π / 2)) x := by
    simpa using ((hasDerivAt_id x).const_mul (π / 2)).sin
  have h2 : HasDerivAt (fun x ↦ logb 2025 x) (x⁻¹ / log 2025) x :=
    (hasDerivAt_log hx).div_const _
  convert h1.sub h2 using 1
  ring

/-- x = 4k + 1（k ≤ 506）で f(x) = sin(πx/2) - log₂₀₂₅ x ≥ 0（4k + 1 ≤ 2025）。 -/
theorem sin_sub_logb_four_mul_add_one_nonneg {k : ℕ} (hk : k ≤ 506) :
    0 ≤ sin (π / 2 * (4 * k + 1)) - logb 2025 (4 * k + 1) := by
  have hk' : (k : ℝ) ≤ 506 := by exact_mod_cast hk
  have h : logb 2025 (4 * k + 1) ≤ logb 2025 2025 :=
    logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  rw [logb_self_eq_one (by norm_num)] at h
  rw [sin_four_mul_add_one]
  linarith

/-- 4k + 1 ≤ x ≤ 4k + 2 で sin(πx/2) は狭義単調減少。 -/
theorem strictAntiOn_sin_falling (k : ℕ) :
    StrictAntiOn (fun x ↦ sin (π / 2 * x)) (Icc (4 * k + 1 : ℝ) (4 * k + 2)) := by
  intro x hx y hy hxy
  simp only
  have hpi := pi_pos
  rw [← sin_sub_four_mul x k, ← sin_sub_four_mul y k, ← cos_sub_pi_div_two,
    ← cos_sub_pi_div_two]
  exact strictAntiOn_cos
    ⟨by nlinarith [mul_nonneg hpi.le (by linarith [hx.1] : (0 : ℝ) ≤ x - 4 * k - 1)],
      by nlinarith [mul_nonneg hpi.le (by linarith [hx.2] : (0 : ℝ) ≤ 4 * k + 2 - x)]⟩
    ⟨by nlinarith [mul_nonneg hpi.le (by linarith [hy.1] : (0 : ℝ) ≤ y - 4 * k - 1)],
      by nlinarith [mul_nonneg hpi.le (by linarith [hy.2] : (0 : ℝ) ≤ 4 * k + 2 - y)]⟩
    (by nlinarith [mul_pos hpi (sub_pos.2 hxy)])

/-- 4k + 1 ≤ x < 4k + 2（k ≤ 506）に解はただ一つ（sin(πx/2) は減少，log₂₀₂₅ x は増加で，
x = 4k + 1 では sin(πx/2) ≥ log₂₀₂₅ x，x = 4k + 2 では sin(πx/2) < log₂₀₂₅ x）。 -/
theorem existsUnique_falling {k : ℕ} (hk : k ≤ 506) :
    ∃! x : ℝ, x ∈ Ico (4 * k + 1 : ℝ) (4 * k + 2) ∧ sin (π / 2 * x) = logb 2025 x := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  set g := fun x ↦ sin (π / 2 * x) - logb 2025 x with hg
  have hanti : StrictAntiOn g (Icc (4 * k + 1) (4 * k + 2)) := by
    intro x hx y hy hxy
    have h1 := strictAntiOn_sin_falling k hx hy hxy
    have h2 := logb_lt_logb (b := 2025) (by norm_num) (by linarith [hx.1]) hxy
    simp only [hg] at h1 ⊢
    linarith
  have hcont : ContinuousOn g (Icc (4 * k + 1) (4 * k + 2)) :=
    continuousOn_sin_sub_logb fun x hx ↦ by linarith [hx.1]
  have hg1 : 0 ≤ g (4 * k + 1) := sin_sub_logb_four_mul_add_one_nonneg hk
  have hg2 : g (4 * k + 2) < 0 := by
    simp only [hg, sin_four_mul_add_two, zero_sub, neg_lt_zero]
    exact logb_pos (by norm_num) (by linarith)
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hg2.le, hg1⟩
  have hx2 : x < 4 * k + 2 := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
  refine ⟨x, ⟨⟨hx.1, hx2⟩, by simp only [hg] at hgx; linarith⟩, ?_⟩
  rintro y ⟨hy, hgy⟩
  exact hanti.injOn ⟨hy.1, hy.2.le⟩ hx (by simp only [hg] at hgx ⊢; linarith)

/-- 1 ≤ k のとき，(1) を a = log 2025，n = k に使うと，f(x) = sin(πx/2) - log₂₀₂₅ x の導関数
(π/2) cos(πx/2) - 1/(x log 2025) は 4k < x < 4k + 1 のただ一つの点 c で 0 になり，
f は [4k, c] で狭義単調増加，[c, 4k + 1] で狭義単調減少。 -/
theorem exists_strictMonoOn_strictAntiOn {k : ℕ} (hk : 1 ≤ k) :
    ∃ c ∈ Ioo (4 * k : ℝ) (4 * k + 1),
      StrictMonoOn (fun x ↦ sin (π / 2 * x) - logb 2025 x) (Icc (4 * k) c) ∧
      StrictAntiOn (fun x ↦ sin (π / 2 * x) - logb 2025 x) (Icc c (4 * k + 1)) := by
  have hpi := pi_gt_three
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL := one_lt_log_2025
  have hL0 : 0 < log 2025 := by linarith
  have h2k : 1 < 2 * k * π := by nlinarith
  have hc0 : 1 / log 2025 < 2 * k * π := by
    rw [div_lt_iff₀ hL0]
    nlinarith
  have ha : 1 / (2 * k * π) < log 2025 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  obtain ⟨t₀, ⟨⟨ht₁, ht₂⟩, heq⟩, -⟩ := part1 hk ha
  have ht₀ : 0 < t₀ := by linarith
  have heq' : t₀ * cos t₀ = 1 / log 2025 := by
    rw [eq_div_iff hL0.ne']
    rw [eq_div_iff ht₀.ne'] at heq
    linarith
  obtain ⟨hleft, hright⟩ := mul_cos_lt_and_gt hc0 ⟨ht₁, ht₂⟩ heq'
  -- f'(x) = (t cos t - 1/log 2025)/x（t = πx/2）
  have hderiv : ∀ x, 0 < x → deriv (fun x ↦ sin (π / 2 * x) - logb 2025 x) x =
      (π / 2 * x * cos (π / 2 * x) - 1 / log 2025) / x := by
    intro x hx
    rw [(hasDerivAt_sin_sub_logb hx.ne').deriv]
    field_simp
  have hct : π / 2 * (2 * t₀ / π) = t₀ := by field_simp
  refine ⟨2 * t₀ / π, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_sin_sub_logb fun x hx ↦ by linarith [hx.1]) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    rw [hderiv x hx0]
    refine div_pos (sub_pos.2 (hleft _ ⟨by nlinarith [hx.1], ?_⟩)) hx0
    rw [← hct]
    nlinarith [hx.2]
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (continuousOn_sin_sub_logb fun x hx ↦ by
        have := hx.1
        have : 0 < 2 * t₀ / π := by positivity
        linarith) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans (by positivity) hx.1
    rw [hderiv x hx0]
    refine div_neg_of_neg_of_pos (sub_neg.2 (hright _ ⟨?_, by nlinarith [hx.2]⟩)) hx0
    rw [← hct]
    nlinarith [hx.1]

/-- 4k ≤ x < 4k + 1（1 ≤ k ≤ 506）に解はただ一つ（f(x) = sin(πx/2) - log₂₀₂₅ x とおくと，
f(4k) < 0 ≤ f(4k + 1) で，f は増加してから減少する）。 -/
theorem existsUnique_rising {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 506) :
    ∃! x : ℝ, x ∈ Ico (4 * k : ℝ) (4 * k + 1) ∧ sin (π / 2 * x) = logb 2025 x := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  set g := fun x ↦ sin (π / 2 * x) - logb 2025 x with hg
  obtain ⟨c, ⟨hc₁, hc₂⟩, hmono, hanti⟩ := exists_strictMonoOn_strictAntiOn hk₁
  have hg0 : g (4 * k) < 0 := by
    simp only [hg, sin_four_mul, zero_sub, neg_lt_zero]
    exact logb_pos (by norm_num) (by linarith)
  have hg1 : 0 ≤ g (4 * k + 1) := sin_sub_logb_four_mul_add_one_nonneg hk₂
  have hgc : g (4 * k + 1) < g c :=
    hanti ⟨le_rfl, hc₂.le⟩ ⟨hc₂.le, le_rfl⟩ hc₂
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hc₁.le
    (continuousOn_sin_sub_logb fun x hx ↦ by linarith [hx.1]) ⟨hg0.le, by linarith⟩
  simp only at hgx
  refine ⟨x, ⟨⟨hx.1, by linarith [hx.2]⟩, by linarith⟩, ?_⟩
  rintro y ⟨hy, hgy⟩
  rcases le_or_gt y c with hyc | hyc
  · exact hmono.injOn ⟨hy.1, hyc⟩ hx (by show _ = _; linarith)
  · have := hanti ⟨hyc.le, hy.2.le⟩ ⟨hc₂.le, le_rfl⟩ hy.2
    linarith

/-- (2) sin(πx/2) = log₂₀₂₅ x を満たす正の実数 x の個数は 1013。 -/
theorem part2 : {x : ℝ | 0 < x ∧ sin (π / 2 * x) = logb 2025 x}.encard = 1013 := by
  -- 4k + 1 ≤ x < 4k + 2（0 ≤ k ≤ 506）の解を rA k，4k ≤ x < 4k + 1（1 ≤ k ≤ 506）の解を rB k とする
  choose! rA hrA using fun k (hk : k ∈ Iic 506) ↦ (existsUnique_falling hk).exists
  choose! rB hrB using fun k (hk : k ∈ Icc 1 506) ↦ (existsUnique_rising hk.1 hk.2).exists
  have hS : {x : ℝ | 0 < x ∧ sin (π / 2 * x) = logb 2025 x} =
      rA '' Iic 506 ∪ rB '' Icc 1 506 := by
    ext x
    constructor
    · rintro ⟨hx0, hx⟩
      obtain ⟨-, h2025⟩ := one_le_and_le_of_eq hx0 hx
      obtain ⟨k, hk₁, hk₂⟩ := exists_mem_Ico_of_eq hx0 hx
      have hk : k ≤ 506 := by
        have : ((4 * k : ℕ) : ℝ) ≤ 2025 := by push_cast; linarith
        have : 4 * k ≤ 2025 := by exact_mod_cast this
        omega
      rcases lt_or_ge x (4 * k + 1) with h | h
      · have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk1
          · have := one_le_and_le_of_eq hx0 hx
            push_cast at h
            linarith [this.1]
          · exact hk1
        exact Or.inr ⟨k, ⟨hk1, hk⟩,
          ((existsUnique_rising hk1 hk).unique (hrB k ⟨hk1, hk⟩) ⟨⟨hk₁, h⟩, hx⟩)⟩
      · exact Or.inl ⟨k, hk, ((existsUnique_falling hk).unique (hrA k hk) ⟨⟨h, hk₂⟩, hx⟩)⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · obtain ⟨⟨h₁, -⟩, h⟩ := hrA k hk
        exact ⟨lt_of_lt_of_le (by positivity) h₁, h⟩
      · obtain ⟨⟨h₁, -⟩, h⟩ := hrB k hk
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
        exact ⟨by linarith, h⟩
  -- 区間どうしは重ならないので，解は区間ごとに異なる
  have hinjA : InjOn rA (Iic 506) := by
    intro j hj k hk hjk
    obtain ⟨⟨hj₁, hj₂⟩, -⟩ := hrA j hj
    obtain ⟨⟨hk₁, hk₂⟩, -⟩ := hrA k hk
    rw [hjk] at hj₁ hj₂
    have h₁ : ((4 * j + 1 : ℕ) : ℝ) < ((4 * k + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h₂ : ((4 * k + 1 : ℕ) : ℝ) < ((4 * j + 2 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 h₁
    have := Nat.cast_lt.1 h₂
    omega
  have hinjB : InjOn rB (Icc 1 506) := by
    intro j hj k hk hjk
    obtain ⟨⟨hj₁, hj₂⟩, -⟩ := hrB j hj
    obtain ⟨⟨hk₁, hk₂⟩, -⟩ := hrB k hk
    rw [hjk] at hj₁ hj₂
    have h₁ : ((4 * j : ℕ) : ℝ) < ((4 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h₂ : ((4 * k : ℕ) : ℝ) < ((4 * j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 h₁
    have := Nat.cast_lt.1 h₂
    omega
  have hdisj : Disjoint (rA '' Iic 506) (rB '' Icc 1 506) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, hj, rfl⟩ ⟨k, hk, hkj⟩
    obtain ⟨⟨hj₁, hj₂⟩, -⟩ := hrA j hj
    obtain ⟨⟨hk₁, hk₂⟩, -⟩ := hrB k hk
    rw [hkj] at hk₁ hk₂
    have h₁ : ((4 * j + 1 : ℕ) : ℝ) < ((4 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h₂ : ((4 * k : ℕ) : ℝ) < ((4 * j + 2 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 h₁
    have := Nat.cast_lt.1 h₂
    omega
  -- 個数は 507 + 506 = 1013
  rw [hS, encard_union_eq hdisj, hinjA.encard_image, hinjB.encard_image, ← Finset.coe_Iic,
    ← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, encard_coe_eq_coe_finsetCard, Nat.card_Iic,
    Nat.card_Icc]
  rfl

end NyushiMath.Chiba.Y2025.LateScience.Problem05
