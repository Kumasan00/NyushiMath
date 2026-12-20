module

public import Mathlib

/-!
# 神戸大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.LateScience.Problem01

open Real Set

/-- f(x) = sin(x + θ) cos x + 1（θ を固定した x の関数）。 -/
noncomputable def f (θ x : ℝ) : ℝ := sin (x + θ) * cos x + 1

/-- 積和の公式 2 sin(x + θ) cos x = sin θ + sin(2x + θ) により，
f(x) = (1/2) sin(2x + θ) + (1/2) sin θ + 1。 -/
theorem f_eq (θ x : ℝ) : f θ x = 1 / 2 * sin (2 * x + θ) + 1 / 2 * sin θ + 1 := by
  have h := two_mul_sin_mul_cos (x + θ) x
  rw [show x + θ - x = θ by ring, show x + θ + x = 2 * x + θ by ring] at h
  rw [f]
  linarith

/-- (1) θ = π/6 のとき，x = π/24 での f(x) の値は (5 + √2)/4。 -/
theorem part1 : f (π / 6) (π / 24) = (5 + √2) / 4 := by
  rw [f_eq, show 2 * (π / 24) + π / 6 = π / 4 by ring, sin_pi_div_four, sin_pi_div_six]
  ring

/-- θ ≤ 2x + θ ≤ π + θ，θ ≤ π/2 より，f(x) は x = π/4 - θ/2 (≥ 0) で最大値
(1/2) sin θ + 3/2 をとる。 -/
theorem isGreatest_f {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    IsGreatest (f θ '' Icc 0 (π / 2)) (1 / 2 * sin θ + 3 / 2) := by
  obtain ⟨h0, h1⟩ := hθ
  refine ⟨⟨π / 4 - θ / 2, ⟨by linarith, by linarith [pi_pos]⟩, ?_⟩, ?_⟩
  · rw [f_eq, show 2 * (π / 4 - θ / 2) + θ = π / 2 by ring, sin_pi_div_two]
    ring
  · rintro _ ⟨x, _, rfl⟩
    rw [f_eq]
    linarith [sin_le_one (2 * x + θ)]

/-- g の条件：0 ≤ θ ≤ π/2 の各 θ について，g(θ) は f(x)（0 ≤ x ≤ π/2）の最大値。 -/
def IsG (g : ℝ → ℝ) : Prop := ∀ θ ∈ Icc 0 (π / 2), IsGreatest (f θ '' Icc 0 (π / 2)) (g θ)

/-- 各 θ について f(x)（0 ≤ x ≤ π/2）の最大値が存在する。したがって条件を満たす g が存在する。 -/
theorem exists_isG : ∃ g, IsG g := by
  exact ⟨fun θ ↦ 1 / 2 * sin θ + 3 / 2, fun _ hθ ↦ isGreatest_f hθ⟩

/-- 0 ≤ θ ≤ π/2 のとき g(θ) = (1/2) sin θ + 3/2。 -/
theorem g_eq {g : ℝ → ℝ} (hg : IsG g) {θ : ℝ} (hθ : θ ∈ Icc 0 (π / 2)) :
    g θ = 1 / 2 * sin θ + 3 / 2 :=
  (hg θ hθ).unique (isGreatest_f hθ)

/-- 原始関数 -(1/2) θ cos θ + (1/2) sin θ + (3/4) θ² により，
∫_0^{π/2} θ((1/2) sin θ + 3/2) dθ = 3π²/16 + 1/2。 -/
theorem integral_mul_g :
    ∫ θ in (0)..(π / 2), θ * (1 / 2 * sin θ + 3 / 2) = 3 * π ^ 2 / 16 + 1 / 2 := by
  have hF : ∀ θ ∈ uIcc 0 (π / 2), HasDerivAt
      (fun θ ↦ -(1 / 2) * θ * cos θ + 1 / 2 * sin θ + 3 / 4 * θ ^ 2)
      (θ * (1 / 2 * sin θ + 3 / 2)) θ := by
    intro θ _
    have := ((((hasDerivAt_id θ).const_mul (-(1 / 2))).mul (hasDerivAt_cos θ)).add
      ((hasDerivAt_sin θ).const_mul (1 / 2))).add ((hasDerivAt_pow 2 θ).const_mul (3 / 4))
    convert this using 1
    · ext
      simp
    · simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero]
  ring

/-- (2) g(θ) を f(x) の最大値とするとき，∫_0^{π/2} θ g(θ) dθ = 3π²/16 + 1/2。 -/
theorem part2 (g : ℝ → ℝ) (hg : IsG g) :
    ∫ θ in (0)..(π / 2), θ * g θ = 3 * π ^ 2 / 16 + 1 / 2 := by
  rw [← integral_mul_g]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (by linarith [pi_pos])] at hθ
  simp only [g_eq hg hθ]

end NyushiMath.Kobe.Y2025.LateScience.Problem01
