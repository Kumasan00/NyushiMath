module

public import Mathlib

/-!
# 神戸大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem04

open Real

/-- g(x) = ∫_a^x f(t) sin(x - t) dt。 -/
noncomputable def g (f : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ t in a..x, f t * sin (x - t)

/-- 加法定理で sin(x - t) を展開し，x の関数をくくり出すと
g(x) = sin x ∫_a^x f(t) cos t dt - cos x ∫_a^x f(t) sin t dt。 -/
theorem g_eq {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    g f a x = sin x * (∫ t in a..x, f t * cos t) - cos x * ∫ t in a..x, f t * sin t := by
  have h : (fun t ↦ f t * sin (x - t)) =
      fun t ↦ sin x * (f t * cos t) - cos x * (f t * sin t) := by
    funext t
    rw [sin_sub]
    ring
  rw [g, h, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · exact (by fun_prop : Continuous fun t ↦ sin x * (f t * cos t)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t ↦ cos x * (f t * sin t)).intervalIntegrable _ _

/-- 積の微分と微分積分学の基本定理により
g'(x) = cos x ∫_a^x f(t) cos t dt + sin x ∫_a^x f(t) sin t dt。 -/
theorem hasDerivAt_g {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (g f a)
      (cos x * (∫ t in a..x, f t * cos t) + sin x * ∫ t in a..x, f t * sin t) x := by
  have hC :=
    ((by fun_prop : Continuous fun t ↦ f t * cos t).integral_hasStrictDerivAt a x).hasDerivAt
  have hS :=
    ((by fun_prop : Continuous fun t ↦ f t * sin t).integral_hasStrictDerivAt a x).hasDerivAt
  have h := ((hasDerivAt_sin x).mul hC).sub ((hasDerivAt_cos x).mul hS)
  rw [show g f a = fun x ↦ sin x * (∫ t in a..x, f t * cos t) - cos x * ∫ t in a..x, f t * sin t
    from funext (g_eq hf a)]
  convert h using 1
  ring

/-- g'(x) を微分すると，f(x)(cos² x + sin² x) - g(x) = f(x) - g(x)。 -/
theorem hasDerivAt_deriv_g {f : ℝ → ℝ} (hf : Continuous f) (a x : ℝ) :
    HasDerivAt (fun x ↦ cos x * (∫ t in a..x, f t * cos t) + sin x * ∫ t in a..x, f t * sin t)
      (f x - g f a x) x := by
  have hC :=
    ((by fun_prop : Continuous fun t ↦ f t * cos t).integral_hasStrictDerivAt a x).hasDerivAt
  have hS :=
    ((by fun_prop : Continuous fun t ↦ f t * sin t).integral_hasStrictDerivAt a x).hasDerivAt
  have h := ((hasDerivAt_cos x).mul hC).add ((hasDerivAt_sin x).mul hS)
  convert h using 1
  rw [g_eq hf]
  linear_combination (-f x) * sin_sq_add_cos_sq x

/-- (1) g は x = a で微分可能で，g'(a) = 0。 -/
theorem part1 {f : ℝ → ℝ} {a : ℝ} (_ha₀ : 0 ≤ a) (_haπ : a ≤ π) (hf : Continuous f) :
    HasDerivAt (g f a) 0 a := by
  have h := hasDerivAt_g hf a a
  simpa using h

/-- (2) g は2回微分可能で，g''(x) = f(x) - g(x)。 -/
theorem part2 {f : ℝ → ℝ} {a : ℝ} (_ha₀ : 0 ≤ a) (_haπ : a ≤ π) (hf : Continuous f) :
    ∃ g' : ℝ → ℝ, (∀ x, HasDerivAt (g f a) (g' x) x) ∧
      ∀ x, HasDerivAt g' (f x - g f a x) x :=
  ⟨_, hasDerivAt_g hf a, hasDerivAt_deriv_g hf a⟩

/-- g(x) = sin x - sin² x ならば，g'(x) = cos x - 2 sin x cos x，
g''(x) = -sin x - 2(cos² x - sin² x) で，(2) より f(x) = g(x) + g''(x) = sin² x - 2cos² x。 -/
theorem f_eq_of_g_eq {f : ℝ → ℝ} {a : ℝ} (hf : Continuous f)
    (hg : ∀ x, g f a x = sin x - sin x ^ 2) (x : ℝ) : f x = sin x ^ 2 - 2 * cos x ^ 2 := by
  have hg' : g f a = fun x ↦ sin x - sin x ^ 2 := funext hg
  -- g'(y) = cos y - 2 sin y cos y
  have hd : ∀ y, cos y * (∫ t in a..y, f t * cos t) + sin y * (∫ t in a..y, f t * sin t) =
      cos y - 2 * sin y * cos y := by
    intro y
    have h₁ := hasDerivAt_g hf a y
    have h₂ : HasDerivAt (fun x ↦ sin x - sin x ^ 2) (cos y - 2 * sin y * cos y) y := by
      convert (hasDerivAt_sin y).sub ((hasDerivAt_sin y).pow 2) using 1
      ring
    rw [hg'] at h₁
    exact h₁.unique h₂
  have h₁ := hasDerivAt_deriv_g hf a x
  rw [funext hd] at h₁
  -- g''(x) = -sin x - 2(cos² x - sin² x)
  have h₂ : HasDerivAt (fun x ↦ cos x - 2 * sin x * cos x)
      (-sin x - 2 * (cos x ^ 2 - sin x ^ 2)) x := by
    convert (hasDerivAt_cos x).sub (((hasDerivAt_sin x).const_mul 2).mul (hasDerivAt_cos x))
      using 1
    ring
  have h := h₁.unique h₂
  rw [hg] at h
  linear_combination h

/-- g(a) = 0 より sin a - sin² a = 0，すなわち sin a = 0 または sin a = 1。 -/
theorem sin_eq_zero_or_one {f : ℝ → ℝ} {a : ℝ} (hg : ∀ x, g f a x = sin x - sin x ^ 2) :
    sin a = 0 ∨ sin a = 1 := by
  have h := hg a
  rw [g, intervalIntegral.integral_same] at h
  have h' : sin a * (1 - sin a) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h' with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by linarith)

/-- (1) より g'(a) = 0 なので cos a - 2 sin a cos a = 0，すなわち cos a = 0 または
sin a = 1/2。 -/
theorem cos_eq_zero_or_sin_eq_half {f : ℝ → ℝ} {a : ℝ} (ha₀ : 0 ≤ a) (haπ : a ≤ π)
    (hf : Continuous f) (hg : ∀ x, g f a x = sin x - sin x ^ 2) :
    cos a = 0 ∨ sin a = 1 / 2 := by
  have h₁ := part1 ha₀ haπ hf
  have h₂ : HasDerivAt (fun x ↦ sin x - sin x ^ 2) (cos a - 2 * sin a * cos a) a := by
    convert (hasDerivAt_sin a).sub ((hasDerivAt_sin a).pow 2) using 1
    ring
  rw [show g f a = fun x ↦ sin x - sin x ^ 2 from funext hg] at h₁
  have h := h₁.unique h₂
  have h' : cos a * (1 - 2 * sin a) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h' with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by linarith)

/-- 0 ≤ a ≤ π で，sin a = 0 または 1，かつ cos a = 0 または sin a = 1/2 ならば a = π/2。 -/
theorem a_eq_pi_div_two {a : ℝ} (ha₀ : 0 ≤ a) (haπ : a ≤ π) (h₁ : sin a = 0 ∨ sin a = 1)
    (h₂ : cos a = 0 ∨ sin a = 1 / 2) : a = π / 2 := by
  have hcos : cos a = 0 := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact h₂
    · rw [h₁] at h₂; norm_num at h₂
    · exact h₂
    · rw [h₁] at h₂; norm_num at h₂
  -- cos は [0, π] で単射
  refine injOn_cos ⟨ha₀, haπ⟩ ⟨by positivity, by linarith [pi_pos]⟩ ?_
  rw [hcos, cos_pi_div_two]

/-- ∫_{π/2}^x (sin² t - 2cos² t) cos t dt = sin³ x - 2 sin x + 1。 -/
theorem integral_mul_cos (x : ℝ) :
    ∫ t in π / 2..x, (sin t ^ 2 - 2 * cos t ^ 2) * cos t = sin x ^ 3 - 2 * sin x + 1 := by
  have h : ∀ t ∈ Set.uIcc (π / 2) x, HasDerivAt (fun t ↦ sin t ^ 3 - 2 * sin t)
      ((sin t ^ 2 - 2 * cos t ^ 2) * cos t) t := by
    intro t _
    convert ((hasDerivAt_sin t).pow 3).sub ((hasDerivAt_sin t).const_mul 2) using 1
    linear_combination (-2 * cos t) * sin_sq_add_cos_sq t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun t ↦ (sin t ^ 2 - 2 * cos t ^ 2) * cos t).intervalIntegrable _ _),
    sin_pi_div_two]
  ring

/-- ∫_{π/2}^x (sin² t - 2cos² t) sin t dt = -cos x + cos³ x。 -/
theorem integral_mul_sin (x : ℝ) :
    ∫ t in π / 2..x, (sin t ^ 2 - 2 * cos t ^ 2) * sin t = -cos x + cos x ^ 3 := by
  have h : ∀ t ∈ Set.uIcc (π / 2) x, HasDerivAt (fun t ↦ -cos t + cos t ^ 3)
      ((sin t ^ 2 - 2 * cos t ^ 2) * sin t) t := by
    intro t _
    convert (hasDerivAt_cos t).neg.add ((hasDerivAt_cos t).pow 3) using 1
    linear_combination (sin t) * sin_sq_add_cos_sq t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun t ↦ (sin t ^ 2 - 2 * cos t ^ 2) * sin t).intervalIntegrable _ _),
    cos_pi_div_two]
  ring

/-- (3) g(x) = sin x - sin² x であることは，f(x) = sin² x - 2cos² x かつ a = π/2 であるための
必要十分条件である。 -/
theorem part3 {f : ℝ → ℝ} {a : ℝ} (ha₀ : 0 ≤ a) (haπ : a ≤ π) (hf : Continuous f) :
    (∀ x, g f a x = sin x - sin x ^ 2) ↔
      (∀ x, f x = sin x ^ 2 - 2 * cos x ^ 2) ∧ a = π / 2 := by
  constructor
  · intro hg
    exact ⟨f_eq_of_g_eq hf hg, a_eq_pi_div_two ha₀ haπ (sin_eq_zero_or_one hg)
      (cos_eq_zero_or_sin_eq_half ha₀ haπ hf hg)⟩
  · rintro ⟨hfx, rfl⟩ x
    rw [g_eq hf, show f = fun x ↦ sin x ^ 2 - 2 * cos x ^ 2 from funext hfx, integral_mul_cos,
      integral_mul_sin]
    linear_combination (sin x ^ 2 - cos x ^ 2) * sin_sq_add_cos_sq x

namespace Alt.Uniqueness

/-- φ'' = -φ を満たし，ある点 x₀ で φ(x₀) = φ'(x₀) = 0 となる関数 φ は恒等的に 0。
（φ'² + φ² の導関数は 2φ'φ'' + 2φφ' = 0 なので φ'² + φ² は定数で，x₀ での値 0 に等しい。） -/
theorem eq_zero_of_hasDerivAt {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' (-φ x) x) {x₀ : ℝ} (h₀ : φ x₀ = 0) (h₀' : φ' x₀ = 0) (x : ℝ) :
    φ x = 0 := by
  have hE : ∀ y, HasDerivAt (fun y ↦ φ' y ^ 2 + φ y ^ 2) 0 y := by
    intro y
    convert ((hφ' y).pow 2).add ((hφ y).pow 2) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun y ↦ (hE y).differentiableAt)
    (fun y ↦ (hE y).deriv) x x₀
  simp only [h₀, h₀'] at hc
  nlinarith [sq_nonneg (φ' x), sq_nonneg (φ x)]

/-- (3) 別解（微分方程式の解の一意性）：g(x) = sin x - sin² x であることは，
f(x) = sin² x - 2cos² x かつ a = π/2 であるための必要十分条件である。
十分性は，φ(x) = g(x) - (sin x - sin² x) が (2) より φ'' = -φ を満たし，
(1) より φ(π/2) = φ'(π/2) = 0 となることから示す。 -/
theorem part3 {f : ℝ → ℝ} {a : ℝ} (ha₀ : 0 ≤ a) (haπ : a ≤ π) (hf : Continuous f) :
    (∀ x, g f a x = sin x - sin x ^ 2) ↔
      (∀ x, f x = sin x ^ 2 - 2 * cos x ^ 2) ∧ a = π / 2 := by
  constructor
  · intro hg
    exact ⟨f_eq_of_g_eq hf hg, a_eq_pi_div_two ha₀ haπ (sin_eq_zero_or_one hg)
      (cos_eq_zero_or_sin_eq_half ha₀ haπ hf hg)⟩
  · rintro ⟨hfx, rfl⟩ x
    obtain ⟨g', hg', hg''⟩ := part2 ha₀ haπ hf
    -- φ(x) = g(x) - (sin x - sin² x)
    have hφ : ∀ y, HasDerivAt (fun y ↦ g f (π / 2) y - (sin y - sin y ^ 2))
        (g' y - (cos y - 2 * sin y * cos y)) y := by
      intro y
      convert (hg' y).sub ((hasDerivAt_sin y).sub ((hasDerivAt_sin y).pow 2)) using 1
      ring
    have hφ' : ∀ y, HasDerivAt (fun y ↦ g' y - (cos y - 2 * sin y * cos y))
        (-(g f (π / 2) y - (sin y - sin y ^ 2))) y := by
      intro y
      convert (hg'' y).sub ((hasDerivAt_cos y).sub
        (((hasDerivAt_sin y).const_mul 2).mul (hasDerivAt_cos y))) using 1
      rw [hfx]
      ring
    have h₀ : g f (π / 2) (π / 2) - (sin (π / 2) - sin (π / 2) ^ 2) = 0 := by
      rw [g, intervalIntegral.integral_same, sin_pi_div_two]
      ring
    have h₀' : g' (π / 2) - (cos (π / 2) - 2 * sin (π / 2) * cos (π / 2)) = 0 := by
      rw [(hg' (π / 2)).unique (part1 ha₀ haπ hf), cos_pi_div_two]
      ring
    have h := eq_zero_of_hasDerivAt hφ hφ' h₀ h₀' x
    linarith

end Alt.Uniqueness

end NyushiMath.Kobe.Y2026.Science.Problem04
