module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem02

open Real

/-- 条件：0 < θ < π/2，cos θ + θ sin θ = a，a sin θ + (θ/π - cos θ) sin θ = 6θ/π²。 -/
def Cond (θ a : ℝ) : Prop :=
  0 < θ ∧ θ < π / 2 ∧ cos θ + θ * sin θ = a ∧
    a * sin θ + (θ / π - cos θ) * sin θ = 6 * θ / π ^ 2

/-- 条件を満たす θ，a が存在する：θ = arcsin(2/π)，a = cos θ + θ sin θ。 -/
theorem exists_cond : ∃ θ a, Cond θ a := by
  have hπ : 0 < π := pi_pos
  have h₂ : 2 / π < 1 := (div_lt_one hπ).2 (by linarith [pi_gt_three])
  have h₀ : 0 < 2 / π := by positivity
  have hs : sin (arcsin (2 / π)) = 2 / π := sin_arcsin (by linarith) h₂.le
  refine ⟨arcsin (2 / π), cos (arcsin (2 / π)) + arcsin (2 / π) * sin (arcsin (2 / π)),
    arcsin_pos.2 h₀, arcsin_lt_pi_div_two.2 h₂, rfl, ?_⟩
  rw [hs]
  field_simp
  ring

/-- a を消去すると θ sin²θ + (θ/π) sin θ = 6θ/π²。 -/
theorem eq_of_cond {θ a : ℝ} (h : Cond θ a) :
    θ * sin θ ^ 2 + θ / π * sin θ = 6 * θ / π ^ 2 := by
  obtain ⟨_, _, ha, h⟩ := h
  rw [← ha] at h
  linarith

/-- θ > 0 で割ると (sin θ - 2/π)(sin θ + 3/π) = 0。 -/
theorem factor_of_cond {θ a : ℝ} (h : Cond θ a) :
    (sin θ - 2 / π) * (sin θ + 3 / π) = 0 := by
  have hθ : 0 < θ := h.1
  have := eq_of_cond h
  have : θ * ((sin θ - 2 / π) * (sin θ + 3 / π)) = 0 := by
    have e : θ * ((sin θ - 2 / π) * (sin θ + 3 / π)) =
        θ * sin θ ^ 2 + θ / π * sin θ - 6 * θ / π ^ 2 := by ring
    rw [e]
    linarith
  exact (mul_eq_zero.1 this).resolve_left hθ.ne'

/-- 0 < θ < π/2 より sin θ > 0。 -/
theorem sin_pos_of_cond {θ a : ℝ} (h : Cond θ a) : 0 < sin θ :=
  sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2.1, pi_pos])

/-- (1) sin θ = 2/π。 -/
theorem part1 {θ a : ℝ} (h : Cond θ a) : sin θ = 2 / π := by
  have hs := sin_pos_of_cond h
  have h3 : 0 < sin θ + 3 / π := by positivity
  have := (mul_eq_zero.1 (factor_of_cond h)).resolve_right h3.ne'
  linarith

/-- sin θ = 2/π < √2/2 = sin(π/4) より θ < π/4。 -/
theorem lt_pi_div_four {θ a : ℝ} (h : Cond θ a) : θ < π / 4 := by
  by_contra hθ
  push Not at hθ
  have hle : sin (π / 4) ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h.2.1.le hθ
  rw [sin_pi_div_four, part1 h, le_div_iff₀ pi_pos] at hle
  have h2 : (1.4 : ℝ) < √2 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  nlinarith [pi_gt_three]

/-- θ < π/4 より θ sin θ < (π/4)(2/π) = 1/2。 -/
theorem mul_sin_lt {θ a : ℝ} (h : Cond θ a) : θ * sin θ < 1 / 2 := by
  have hθ := lt_pi_div_four h
  rw [part1 h]
  calc θ * (2 / π) < π / 4 * (2 / π) := mul_lt_mul_of_pos_right hθ (by positivity)
    _ = 1 / 2 := by field_simp; ring

/-- cos θ > 0，cos²θ = 1 - 4/π² < 16/25（π < 10/3）より cos θ < 4/5。 -/
theorem cos_lt {θ a : ℝ} (h : Cond θ a) : cos θ < 4 / 5 := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2.1⟩
  have hsq : cos θ ^ 2 = 1 - (2 / π) ^ 2 := by rw [← part1 h, ← cos_sq_add_sin_sq θ]; ring
  have hπ : π < 10 / 3 := by linarith [pi_lt_d2]
  have h4 : 9 / 25 < (2 / π) ^ 2 := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    nlinarith [pi_pos]
  nlinarith

/-- (2) a < 1.3。 -/
theorem part2 {θ a : ℝ} (h : Cond θ a) : a < 1.3 := by
  rw [← h.2.2.1]
  linarith [cos_lt h, mul_sin_lt h]

namespace Alt.Monotone

/-- f(x) = cos x + x sin x は 0 ≤ x ≤ π/2 で狭義単調増加（f'(x) = x cos x > 0）。 -/
theorem strictMonoOn_f :
    StrictMonoOn (fun x ↦ cos x + x * sin x) (Set.Icc 0 (π / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  have hd : deriv (fun x ↦ cos x + x * sin x) x = x * cos x := by
    have : HasDerivAt (fun x ↦ cos x + x * sin x) (-sin x + (1 * sin x + x * cos x)) x :=
      (hasDerivAt_cos x).add ((hasDerivAt_id x).mul (hasDerivAt_sin x))
    rw [this.deriv]
    ring
  rw [hd]
  exact mul_pos hx.1 (cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩)

/-- (2) 別解（単調性）：f(x) = cos x + x sin x は増加で θ < π/4 だから，
a = f(θ) < f(π/4) = (√2/2)(1 + π/4) < 1.3。 -/
theorem part2 {θ a : ℝ} (h : Cond θ a) : a < 1.3 := by
  have hθ := lt_pi_div_four h
  have hlt := strictMonoOn_f ⟨h.1.le, h.2.1.le⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hθ
  simp only [cos_pi_div_four, sin_pi_div_four] at hlt
  rw [← h.2.2.1]
  have h2 : √2 < 1.415 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  nlinarith [pi_lt_d2, sqrt_nonneg 2]

end Alt.Monotone

end NyushiMath.Chiba.Y2025.LateScience.Problem02
