module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateHumanities.Problem04

open Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- x₁(t) = 2cos t - cos 2t。 -/
noncomputable def x₁ (t : ℝ) : ℝ := 2 * cos t - cos (2 * t)

/-- y₁(t) = 2sin t - sin 2t。 -/
noncomputable def y₁ (t : ℝ) : ℝ := 2 * sin t - sin (2 * t)

/-- x₂(t) = 3cos t - cos 3t。 -/
noncomputable def x₂ (t : ℝ) : ℝ := 3 * cos t - cos (3 * t)

/-- y₂(t) = 3sin t - sin 3t。 -/
noncomputable def y₂ (t : ℝ) : ℝ := 3 * sin t - sin (3 * t)

/-- (1) の点 (x₁(t), y₁(t))。 -/
noncomputable def P₁ (t : ℝ) : Plane := !₂[x₁ t, y₁ t]

/-- (1) の点 (x₂(t), y₂(t))。 -/
noncomputable def P₂ (t : ℝ) : Plane := !₂[x₂ t, y₂ t]

/-- (1) の f(t)：2点 (x₁(t), y₁(t)) と (x₂(t), y₂(t)) の距離。 -/
noncomputable def f (t : ℝ) : ℝ := dist (P₁ t) (P₂ t)

/-- (2) の g(t) = x₁(t)y₂(t) - x₂(t)y₁(t)。 -/
noncomputable def g (t : ℝ) : ℝ := x₁ t * y₂ t - x₂ t * y₁ t

/-- f(t)² = 3 - 2cos 2t（成分ごとに展開し，加法定理で cos(2t - t) などをまとめる）。 -/
theorem f_sq (t : ℝ) : f t ^ 2 = 3 - 2 * cos (2 * t) := by
  have h₁ := cos_sub (2 * t) t
  have h₂ := cos_sub (3 * t) t
  have h₃ := cos_sub (3 * t) (2 * t)
  rw [show 2 * t - t = t by ring] at h₁
  rw [show 3 * t - t = 2 * t by ring] at h₂
  rw [show 3 * t - 2 * t = t by ring] at h₃
  rw [f, EuclideanSpace.dist_sq_eq]
  simp only [P₁, P₂, Fin.sum_univ_two, Real.dist_eq, sq_abs, x₁, y₁, x₂, y₂,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (-2) * h₁ + 2 * h₂ + 2 * h₃ + sin_sq_add_cos_sq t +
    sin_sq_add_cos_sq (2 * t) + sin_sq_add_cos_sq (3 * t)

/-- f(t) = √(3 - 2cos 2t)（f(t) ≥ 0 だから）。 -/
theorem f_eq (t : ℝ) : f t = √(3 - 2 * cos (2 * t)) := by
  rw [← f_sq]
  exact (Real.sqrt_sq dist_nonneg).symm

/-- (1) 0 ≤ t ≤ π で，f(t) は t = π/2 のとき最大値 √5，t = 0, π のとき最小値 1 をとる。 -/
theorem part1 :
    IsGreatest (f '' Set.Icc 0 π) √5 ∧ {t ∈ Set.Icc 0 π | f t = √5} = {π / 2} ∧
      IsLeast (f '' Set.Icc 0 π) 1 ∧ {t ∈ Set.Icc 0 π | f t = 1} = {0, π} := by
  -- -1 ≤ cos 2t ≤ 1 より 1 ≤ f(t)² ≤ 5
  have hle : ∀ t, f t ≤ √5 := fun t ↦ by
    rw [f_eq]
    exact Real.sqrt_le_sqrt (by linarith [neg_one_le_cos (2 * t)])
  have hge : ∀ t, 1 ≤ f t := fun t ↦ by
    rw [f_eq, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [cos_le_one (2 * t)])
  have hpi2 : f (π / 2) = √5 := by
    rw [f_eq, show 2 * (π / 2) = π by ring, cos_pi]
    norm_num
  have h0 : f 0 = 1 := by
    rw [f_eq]
    norm_num
  have hpi : f π = 1 := by
    rw [f_eq, cos_two_mul, cos_pi]
    norm_num
  have hmem : π / 2 ∈ Set.Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  refine ⟨⟨⟨π / 2, hmem, hpi2⟩, ?_⟩, ?_, ⟨⟨0, ⟨le_rfl, pi_pos.le⟩, h0⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact hle t
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, hft⟩
      -- f(t) = √5 のとき cos 2t = -1，すなわち cos t = 0
      have h5 : f t ^ 2 = 5 := by rw [hft, Real.sq_sqrt (by norm_num)]
      rw [f_sq, cos_two_mul] at h5
      have hc : cos t = cos (π / 2) := by
        rw [cos_pi_div_two]
        nlinarith
      exact injOn_cos ht hmem hc
    · rintro rfl
      exact ⟨hmem, hpi2⟩
  · rintro _ ⟨t, -, rfl⟩
    exact hge t
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, hft⟩
      -- f(t) = 1 のとき cos 2t = 1，すなわち sin t = 0
      have h1 : f t ^ 2 = 1 := by rw [hft]; norm_num
      rw [f_sq, cos_two_mul] at h1
      have hs : sin t = 0 := by
        have : sin t ^ 2 = 0 := by linear_combination (1 / 4) * h1 + sin_sq_add_cos_sq t
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      rcases ht.1.eq_or_lt with h | h
      · exact .inl h.symm
      rcases ht.2.eq_or_lt with h' | h'
      · exact .inr h'
      exact absurd hs (sin_pos_of_pos_of_lt_pi h h').ne'
    · rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, pi_pos.le⟩, h0⟩
      · exact ⟨⟨pi_pos.le, le_rfl⟩, hpi⟩

/-- g(t) = -2sin 2t + 4sin t（展開し，加法定理で sin(3t - t) などをまとめる）。 -/
theorem g_eq (t : ℝ) : g t = -2 * sin (2 * t) + 4 * sin t := by
  have h₁ := sin_sub (3 * t) t
  have h₂ := sin_sub (2 * t) t
  have h₃ := sin_sub (3 * t) (2 * t)
  rw [show 3 * t - t = 2 * t by ring] at h₁
  rw [show 2 * t - t = t by ring] at h₂
  rw [show 3 * t - 2 * t = t by ring] at h₃
  rw [g, x₁, y₁, x₂, y₂]
  linear_combination 2 * h₁ - 3 * h₂ - h₃

/-- g(t) = 4sin t (1 - cos t)。 -/
theorem g_eq_mul (t : ℝ) : g t = 4 * sin t * (1 - cos t) := by
  rw [g_eq, sin_two_mul]
  ring

/-- g(t)² = 16(1 + cos t)(1 - cos t)³。 -/
theorem g_sq (t : ℝ) : g t ^ 2 = 16 * ((1 + cos t) * (1 - cos t) ^ 3) := by
  rw [g_eq_mul]
  linear_combination 16 * (1 - cos t) ^ 2 * sin_sq_add_cos_sq t

/-- h(x) = (1 + x)(1 - x)³ は x = -1/2 のとき最大値 27/16 をとる
（27/16 - h(x) = (x + 1/2)²((x - 3/2)² + 1/2)）。 -/
theorem h_le (x : ℝ) : (1 + x) * (1 - x) ^ 3 ≤ 27 / 16 ∧
    ((1 + x) * (1 - x) ^ 3 = 27 / 16 → x = -1 / 2) := by
  have key : 27 / 16 - (1 + x) * (1 - x) ^ 3 = (x + 1 / 2) ^ 2 * ((x - 3 / 2) ^ 2 + 1 / 2) := by
    ring
  refine ⟨by nlinarith [sq_nonneg (x + 1 / 2), sq_nonneg (x - 3 / 2)], fun h ↦ ?_⟩
  rw [h, sub_self, eq_comm, mul_eq_zero] at key
  rcases key with key | key
  · linear_combination (pow_eq_zero_iff (n := 2) (by norm_num)).1 key
  · nlinarith [sq_nonneg (x - 3 / 2)]

/-- cos(2π/3) = -1/2，sin(2π/3) = √3/2。 -/
theorem cos_sin_two_pi_div_three : cos (2 * π / 3) = -1 / 2 ∧ sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_three,
    sin_pi_div_three]
  norm_num

/-- (2) 0 ≤ t ≤ π で，g(t) は t = 2π/3 のとき最大値 3√3 をとる。 -/
theorem part2 :
    IsGreatest (g '' Set.Icc 0 π) (3 * √3) ∧ {t ∈ Set.Icc 0 π | g t = 3 * √3} = {2 * π / 3} := by
  obtain ⟨hc, hs⟩ := cos_sin_two_pi_div_three
  have hmem : 2 * π / 3 ∈ Set.Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hval : g (2 * π / 3) = 3 * √3 := by
    rw [g_eq_mul, hc, hs]
    ring
  have h27 : (3 * √3) ^ 2 = 27 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨⟨⟨2 * π / 3, hmem, hval⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    -- g(t)² = 16h(cos t) ≤ 27
    have : g t ^ 2 ≤ (3 * √3) ^ 2 := by
      rw [g_sq, h27]
      linarith [(h_le (cos t)).1]
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, hgt⟩
      -- g(t) = 3√3 のとき h(cos t) = 27/16，すなわち cos t = -1/2
      have : g t ^ 2 = 27 := by rw [hgt, h27]
      rw [g_sq] at this
      have hct : cos t = cos (2 * π / 3) := by
        rw [hc]
        exact (h_le (cos t)).2 (by linarith)
      exact injOn_cos ht hmem hct
    · rintro rfl
      exact ⟨hmem, hval⟩

namespace Alt.Deriv

/-- g'(t) = 4(1 - cos t)(2cos t + 1)（g(t) = -2sin 2t + 4sin t を微分する）。 -/
theorem hasDerivAt_g (t : ℝ) : HasDerivAt g (4 * (1 - cos t) * (2 * cos t + 1)) t := by
  have h : HasDerivAt (fun t ↦ -2 * sin (2 * t) + 4 * sin t)
      (-2 * (cos (2 * t) * (2 * 1)) + 4 * cos t) t :=
    (((hasDerivAt_id' t).const_mul 2).sin.const_mul (-2)).add ((hasDerivAt_sin t).const_mul 4)
  convert h using 1
  · funext s
    exact g_eq s
  · rw [cos_two_mul]
    ring

/-- 0 ≤ t ≤ 2π/3 で g は増加する（0 < t < 2π/3 で -1/2 < cos t < 1 だから g'(t) > 0）。 -/
theorem strictMonoOn_g : StrictMonoOn g (Set.Icc 0 (2 * π / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_g t).continuousAt).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_g t).deriv]
  have hpi : 2 * π / 3 < π := by linarith [pi_pos]
  have h₁ : cos t < 1 := by
    rw [← cos_zero]
    exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨ht.1.le, by linarith [ht.2]⟩ ht.1
  have h₂ : -1 / 2 < cos t := by
    rw [← cos_sin_two_pi_div_three.1]
    exact strictAntiOn_cos ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by positivity, hpi.le⟩ ht.2
  have : 0 < 1 - cos t := by linarith
  have : 0 < 2 * cos t + 1 := by linarith
  positivity

/-- 2π/3 ≤ t ≤ π で g は減少する（2π/3 < t < π で cos t < -1/2 だから g'(t) < 0）。 -/
theorem strictAntiOn_g : StrictAntiOn g (Set.Icc (2 * π / 3) π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_g t).continuousAt).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(hasDerivAt_g t).deriv]
  have h₂ : cos t < -1 / 2 := by
    rw [← cos_sin_two_pi_div_three.1]
    exact strictAntiOn_cos ⟨by positivity, by linarith [pi_pos]⟩ ⟨by linarith [ht.1, pi_pos],
      ht.2.le⟩ ht.1
  have : 0 < 4 * (1 - cos t) := by linarith
  exact mul_neg_of_pos_of_neg this (by linarith)

/-- (2) 別解（g(t) の増減）：0 ≤ t ≤ π で，g(t) は t = 2π/3 のとき最大値 3√3 をとる。 -/
theorem part2 :
    IsGreatest (g '' Set.Icc 0 π) (3 * √3) ∧ {t ∈ Set.Icc 0 π | g t = 3 * √3} = {2 * π / 3} := by
  obtain ⟨hc, hs⟩ := cos_sin_two_pi_div_three
  have hmem : 2 * π / 3 ∈ Set.Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have hval : g (2 * π / 3) = 3 * √3 := by
    rw [g_eq_mul, hc, hs]
    ring
  -- t ≠ 2π/3 なら増減より g(t) < g(2π/3)
  have hlt : ∀ t ∈ Set.Icc 0 π, t ≠ 2 * π / 3 → g t < 3 * √3 := by
    intro t ht hne
    rw [← hval]
    rcases lt_or_gt_of_ne hne with h | h
    · exact strictMonoOn_g ⟨ht.1, h.le⟩ ⟨hmem.1, le_rfl⟩ h
    · exact strictAntiOn_g ⟨le_rfl, hmem.2⟩ ⟨h.le, ht.2⟩ h
  refine ⟨⟨⟨2 * π / 3, hmem, hval⟩, ?_⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_cases h : t = 2 * π / 3
    · rw [h, hval]
    · exact (hlt t ht h).le
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht, hgt⟩
      by_contra h
      exact (hlt t ht h).ne hgt
    · rintro rfl
      exact ⟨hmem, hval⟩

end Alt.Deriv

end NyushiMath.YNU.Y2026.LateHumanities.Problem04
