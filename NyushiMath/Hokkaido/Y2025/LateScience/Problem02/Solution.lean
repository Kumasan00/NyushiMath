module

public import Mathlib

/-!
# 北海道大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.LateScience.Problem02

open Real

/-- (1) の θ の範囲：π/6 ≤ θ ≤ π/2。 -/
noncomputable def D : Set ℝ := Set.Icc (π / 6) (π / 2)

/-- (1) の関数 f(θ) = -cos θ/(2 sin θ) + cos θ。 -/
noncomputable def f (θ : ℝ) : ℝ := -cos θ / (2 * sin θ) + cos θ

/-- D 上で sin θ > 0（sin θ ≥ 1/2）。 -/
theorem sin_pos_of_mem_D {θ : ℝ} (hθ : θ ∈ D) : 0 < sin θ := by
  apply sin_pos_of_pos_of_lt_pi <;> linarith [hθ.1, hθ.2, pi_pos]

/-- f'(θ) = (1 - 2 sin³θ)/(2 sin²θ)。 -/
theorem hasDerivAt_f {θ : ℝ} (hs : sin θ ≠ 0) :
    HasDerivAt f ((1 - 2 * sin θ ^ 3) / (2 * sin θ ^ 2)) θ := by
  change HasDerivAt (fun θ => -cos θ / (2 * sin θ) + cos θ) _ θ
  have h := (((hasDerivAt_cos θ).neg).div ((hasDerivAt_sin θ).const_mul 2)
    (mul_ne_zero two_ne_zero hs)).add (hasDerivAt_cos θ)
  convert h using 1
  simp only [Pi.neg_apply]
  field_simp
  linear_combination -sin_sq_add_cos_sq θ

/-- sin θ₀ = 2^(-1/3)（sin³θ₀ = 1/2）となる θ₀ が π/6 < θ₀ < π/2 にある。 -/
theorem exists_sin_eq : ∃ θ₀ ∈ Set.Ioo (π / 6) (π / 2), sin θ₀ = 2 ^ (-(1 / 3) : ℝ) := by
  have h1 : (2 : ℝ) ^ (-(1 / 3) : ℝ) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 : 1 / 2 < (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by norm_num]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hs : sin (arcsin (2 ^ (-(1 / 3) : ℝ))) = 2 ^ (-(1 / 3) : ℝ) :=
    sin_arcsin (by linarith) h1.le
  refine ⟨arcsin (2 ^ (-(1 / 3) : ℝ)), ⟨?_, ?_⟩, hs⟩
  · by_contra h
    push Not at h
    have := sin_le_sin_of_le_of_le_pi_div_two (neg_pi_div_two_le_arcsin _)
      (by linarith [pi_pos]) h
    rw [hs, sin_pi_div_six] at this
    linarith
  · exact (arcsin_lt_pi_div_two).2 h1

/-- sin θ₀ = 2^(-1/3) のとき sin³θ₀ = 1/2。 -/
theorem sin_pow_three_eq {θ₀ : ℝ} (hs₀ : sin θ₀ = 2 ^ (-(1 / 3) : ℝ)) : sin θ₀ ^ 3 = 1 / 2 := by
  rw [hs₀, ← rpow_natCast, ← rpow_mul (by norm_num)]
  norm_num

/-- π/6 ≤ θ < θ₀ では f'(θ) > 0。 -/
theorem deriv_f_pos {θ₀ θ : ℝ} (h₀ : θ₀ ∈ Set.Ioo (π / 6) (π / 2))
    (hs₀ : sin θ₀ = 2 ^ (-(1 / 3) : ℝ)) (h1 : π / 6 ≤ θ) (h2 : θ < θ₀) :
    0 < (1 - 2 * sin θ ^ 3) / (2 * sin θ ^ 2) := by
  have hpos := sin_pos_of_mem_D ⟨h1, (h2.trans h₀.2).le⟩
  have hlt : sin θ < sin θ₀ :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) h₀.2.le h2
  have h3 := sin_pow_three_eq hs₀
  have : sin θ ^ 3 < sin θ₀ ^ 3 := pow_lt_pow_left₀ hlt hpos.le (by norm_num)
  apply div_pos <;> nlinarith

/-- θ₀ < θ ≤ π/2 では f'(θ) < 0。 -/
theorem deriv_f_neg {θ₀ θ : ℝ} (h₀ : θ₀ ∈ Set.Ioo (π / 6) (π / 2))
    (hs₀ : sin θ₀ = 2 ^ (-(1 / 3) : ℝ)) (h1 : θ₀ < θ) (h2 : θ ≤ π / 2) :
    (1 - 2 * sin θ ^ 3) / (2 * sin θ ^ 2) < 0 := by
  have hpos₀ := sin_pos_of_mem_D ⟨h₀.1.le, h₀.2.le⟩
  have hlt : sin θ₀ < sin θ :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos, h₀.1]) h2 h1
  have h3 := sin_pow_three_eq hs₀
  have : sin θ₀ ^ 3 < sin θ ^ 3 := pow_lt_pow_left₀ hlt hpos₀.le (by norm_num)
  apply div_neg_of_neg_of_pos
  · nlinarith
  · have := hpos₀.trans hlt
    positivity

/-- f は π/6 ≤ θ ≤ θ₀ で増加する。 -/
theorem strictMonoOn_f {θ₀ : ℝ} (h₀ : θ₀ ∈ Set.Ioo (π / 6) (π / 2))
    (hs₀ : sin θ₀ = 2 ^ (-(1 / 3) : ℝ)) : StrictMonoOn f (Set.Icc (π / 6) θ₀) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun θ hθ => (hasDerivAt_f (sin_pos_of_mem_D
      ⟨hθ.1, hθ.2.trans h₀.2.le⟩).ne').continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hasDerivAt_f (sin_pos_of_mem_D ⟨hθ.1.le, (hθ.2.trans h₀.2).le⟩).ne').deriv]
    exact deriv_f_pos h₀ hs₀ hθ.1.le hθ.2

/-- f は θ₀ ≤ θ ≤ π/2 で減少する。 -/
theorem strictAntiOn_f {θ₀ : ℝ} (h₀ : θ₀ ∈ Set.Ioo (π / 6) (π / 2))
    (hs₀ : sin θ₀ = 2 ^ (-(1 / 3) : ℝ)) : StrictAntiOn f (Set.Icc θ₀ (π / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun θ hθ => (hasDerivAt_f (sin_pos_of_mem_D
      ⟨h₀.1.le.trans hθ.1, hθ.2⟩).ne').continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hasDerivAt_f (sin_pos_of_mem_D ⟨(h₀.1.trans hθ.1).le, hθ.2.le⟩).ne').deriv]
    exact deriv_f_neg h₀ hs₀ hθ.1 hθ.2.le

/-- 最大値 f(θ₀) = (1 - 2^(-2/3))^(3/2)。 -/
theorem f_theta0 {θ₀ : ℝ} (h₀ : θ₀ ∈ Set.Ioo (π / 6) (π / 2))
    (hs₀ : sin θ₀ = 2 ^ (-(1 / 3) : ℝ)) :
    f θ₀ = (1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ) := by
  have hs := sin_pos_of_mem_D ⟨h₀.1.le, h₀.2.le⟩
  have hc : 0 < cos θ₀ := cos_pos_of_mem_Ioo ⟨by linarith [h₀.1, pi_pos], h₀.2⟩
  have h3 := sin_pow_three_eq hs₀
  -- 1/(2 sin θ₀) = sin²θ₀ より f(θ₀) = cos θ₀ (1 - sin²θ₀) = cos³θ₀
  have hinv : 1 / (2 * sin θ₀) = sin θ₀ ^ 2 := by
    field_simp
    linarith
  have hf : f θ₀ = cos θ₀ ^ 3 := by
    unfold f
    rw [neg_div, div_eq_mul_one_div, hinv]
    linear_combination (-cos θ₀) * sin_sq_add_cos_sq θ₀
  -- 1 - 2^(-2/3) = 1 - sin²θ₀ = cos²θ₀
  have h2 : (1 - 2 ^ (-(2 / 3) : ℝ)) = cos θ₀ ^ 2 := by
    rw [show (2 : ℝ) ^ (-(2 / 3) : ℝ) = sin θ₀ ^ 2 by
      rw [hs₀, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num]
    linarith [sin_sq_add_cos_sq θ₀]
  rw [hf, h2, ← rpow_natCast (cos θ₀) 2, ← rpow_mul hc.le]
  norm_num

/-- f(π/6) = 0。 -/
theorem f_pi_div_six : f (π / 6) = 0 := by
  unfold f
  rw [sin_pi_div_six]
  ring

/-- f(π/2) = 0。 -/
theorem f_pi_div_two : f (π / 2) = 0 := by
  unfold f
  rw [cos_pi_div_two]
  ring

/-- (1) π/6 ≤ θ ≤ π/2 における f の最大値は (1 - 2^(-2/3))^(3/2)，最小値は 0 で，最小値をとる θ は
π/6，π/2。 -/
theorem part1 :
    IsGreatest (f '' D) ((1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ)) ∧ IsLeast (f '' D) 0 ∧
      {θ | θ ∈ D ∧ IsMinOn f D θ} = {π / 6, π / 2} := by
  obtain ⟨θ₀, h₀, hs₀⟩ := exists_sin_eq
  have hmono := strictMonoOn_f h₀ hs₀
  have hanti := strictAntiOn_f h₀ hs₀
  have h6 : π / 6 < π / 2 := by linarith [pi_pos]
  -- 増減表：θ₀ を境に増加から減少に変わる
  have hle : ∀ θ ∈ D, f θ ≤ f θ₀ := by
    rintro θ ⟨h1, h2⟩
    rcases le_total θ θ₀ with h | h
    · exact hmono.monotoneOn ⟨h1, h⟩ ⟨h₀.1.le, le_rfl⟩ h
    · exact hanti.antitoneOn ⟨le_rfl, h₀.2.le⟩ ⟨h, h2⟩ h
  -- 最小値は両端でとり，それ以外では 0 より大きい
  have hpos : ∀ θ ∈ D, θ ≠ π / 6 → θ ≠ π / 2 → 0 < f θ := by
    rintro θ ⟨h1, h2⟩ hne1 hne2
    rcases le_total θ θ₀ with h | h
    · rw [← f_pi_div_six]
      exact hmono ⟨le_rfl, h₀.1.le⟩ ⟨h1, h⟩ (lt_of_le_of_ne h1 (Ne.symm hne1))
    · rw [← f_pi_div_two]
      exact hanti ⟨h, h2⟩ ⟨h₀.2.le, le_rfl⟩ (lt_of_le_of_ne h2 hne2)
  have hnonneg : ∀ θ ∈ D, 0 ≤ f θ := by
    intro θ hθ
    by_cases hne1 : θ = π / 6
    · rw [hne1, f_pi_div_six]
    by_cases hne2 : θ = π / 2
    · rw [hne2, f_pi_div_two]
    exact (hpos θ hθ hne1 hne2).le
  have hD6 : π / 6 ∈ D := ⟨le_rfl, h6.le⟩
  have hD2 : π / 2 ∈ D := ⟨h6.le, le_rfl⟩
  refine ⟨⟨⟨θ₀, ⟨h₀.1.le, h₀.2.le⟩, f_theta0 h₀ hs₀⟩, ?_⟩,
    ⟨⟨π / 6, hD6, f_pi_div_six⟩, ?_⟩, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    rw [← f_theta0 h₀ hs₀]
    exact hle θ hθ
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hnonneg θ hθ
  · ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hθ, hmin⟩
      by_contra hne
      push Not at hne
      have := hmin hD6
      simp only [Set.mem_ofPred_eq, f_pi_div_six] at this
      exact absurd (hpos θ hθ hne.1 hne.2) (not_lt.2 this)
    · rintro (rfl | rfl)
      · refine ⟨hD6, fun θ hθ => ?_⟩
        simp only [Set.mem_ofPred_eq, f_pi_div_six]
        exact hnonneg θ hθ
      · refine ⟨hD2, fun θ hθ => ?_⟩
        simp only [Set.mem_ofPred_eq, f_pi_div_two]
        exact hnonneg θ hθ

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 P(0, a)。 -/
noncomputable def P (a : ℝ) : Plane := !₂[0, a]

/-- 点 Q(b, 0)。 -/
noncomputable def Q (b : ℝ) : Plane := !₂[b, 0]

/-- 条件：a ≥ 1/2，b ≥ 0，かつ線分 PQ の長さが 1。 -/
def Cond (a b : ℝ) : Prop := 1 / 2 ≤ a ∧ 0 ≤ b ∧ dist (P a) (Q b) = 1

/-- 直線 y = 1/2。 -/
def line : Set Plane := {X | X 1 = 1 / 2}

/-- PQ² = a² + b²。 -/
theorem dist_P_Q_sq (a b : ℝ) : dist (P a) (Q b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [P, Q, Fin.sum_univ_two]
  ring

/-- 条件は a = sin θ，b = cos θ（π/6 ≤ θ ≤ π/2）と置けることと同値。 -/
theorem cond_iff (a b : ℝ) : Cond a b ↔ ∃ θ ∈ D, a = sin θ ∧ b = cos θ := by
  constructor
  · rintro ⟨ha, hb, hd⟩
    have h := dist_P_Q_sq a b
    rw [hd] at h
    have ha1 : a ≤ 1 := by nlinarith
    refine ⟨arcsin a, ⟨?_, arcsin_le_pi_div_two a⟩, (sin_arcsin (by linarith) ha1).symm, ?_⟩
    · calc π / 6 = arcsin (sin (π / 6)) :=
            (arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])).symm
        _ = arcsin (1 / 2) := by rw [sin_pi_div_six]
        _ ≤ arcsin a := arcsin_le_arcsin ha
    · rw [cos_arcsin, ← sqrt_sq hb]
      congr 1
      linarith
  · rintro ⟨θ, hθ, rfl, rfl⟩
    refine ⟨?_, cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩, ?_⟩
    · rw [← sin_pi_div_six]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ.2 hθ.1
    · have h := dist_P_Q_sq (sin θ) (cos θ)
      rw [sin_sq_add_cos_sq] at h
      nlinarith [dist_nonneg (x := P (sin θ)) (y := Q (cos θ))]

/-- a ≥ 1/2 のとき，線分 PQ と直線 y = 1/2 の共有点は (b(1 - 1/(2a)), 1/2)。 -/
theorem mem_segment_inter_line_iff {a b : ℝ} (ha : 1 / 2 ≤ a) {X : Plane} :
    X ∈ segment ℝ (P a) (Q b) ∩ line ↔ X 0 = b * (1 - 1 / (2 * a)) ∧ X 1 = 1 / 2 := by
  have ha0 : a ≠ 0 := by positivity
  rw [segment_eq_image']
  constructor
  · rintro ⟨⟨t, -, rfl⟩, hX⟩
    simp only [line, Set.mem_ofPred_eq] at hX
    simp only [P, Q, Fin.isValue, PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.smul_apply, PiLp.sub_apply, zero_sub, smul_eq_mul, mul_neg, one_div,
      Matrix.cons_val_zero, sub_zero, zero_add, mul_inv_rev] at hX ⊢
    -- 線分上の点 (bt, a(1 - t)) の y 座標が 1/2 なので t = 1 - 1/(2a)
    have ht : t = 1 - 1 / (2 * a) := by field_simp; linarith
    exact ⟨by rw [ht]; ring, hX⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨1 - 1 / (2 * a), ⟨?_, ?_⟩, ?_⟩, h1⟩
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have : 0 ≤ 1 / (2 * a) := by positivity
      linarith
    · ext i
      fin_cases i
      · simp [P, Q, h0]
        ring
      · simp [P, Q, h1]
        field_simp
        ring

/-- a = sin θ，b = cos θ のとき，共有点の x 座標 b(1 - 1/(2a)) は f(θ)。 -/
theorem x_eq_f (θ : ℝ) : cos θ * (1 - 1 / (2 * sin θ)) = f θ := by
  unfold f
  ring

/-- (2) 線分 PQ と直線 y = 1/2 との共有点の x 座標が動く範囲は 0 ≤ x ≤ (1 - 2^(-2/3))^(3/2)。 -/
theorem part2 (x : ℝ) :
    (∃ a b X, Cond a b ∧ X ∈ segment ℝ (P a) (Q b) ∩ line ∧ X 0 = x) ↔
      x ∈ Set.Icc 0 ((1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ)) := by
  obtain ⟨⟨θ₀, hθ₀, hfθ₀⟩, hmax⟩ := part1.1
  obtain ⟨_, hmin⟩ := part1.2.1
  constructor
  · rintro ⟨a, b, X, hab, hX, rfl⟩
    obtain ⟨θ, hθ, rfl, rfl⟩ := (cond_iff a b).1 hab
    rw [(mem_segment_inter_line_iff hab.1).1 hX |>.1, x_eq_f]
    exact ⟨hmin ⟨θ, hθ, rfl⟩, hmax ⟨θ, hθ, rfl⟩⟩
  · intro hx
    -- f は連続で，π/6 で 0，θ₀ で最大値をとるので，その間の値をすべてとる
    have hcont : ContinuousOn f (Set.Icc (π / 6) θ₀) := fun θ hθ =>
      (hasDerivAt_f (sin_pos_of_mem_D ⟨hθ.1, hθ.2.trans hθ₀.2⟩).ne').continuousAt
        |>.continuousWithinAt
    rw [← f_pi_div_six, ← hfθ₀] at hx
    obtain ⟨θ, hθ, rfl⟩ := intermediate_value_Icc hθ₀.1 hcont hx
    have hθD : θ ∈ D := ⟨hθ.1, hθ.2.trans hθ₀.2⟩
    have hab := (cond_iff (sin θ) (cos θ)).2 ⟨θ, hθD, rfl, rfl⟩
    refine ⟨sin θ, cos θ, !₂[f θ, 1 / 2], hab, (mem_segment_inter_line_iff hab.1).2 ?_, ?_⟩
    · constructor
      · simp only [Fin.isValue, one_div, Matrix.cons_val_zero, mul_inv_rev]
        rw [← x_eq_f]
        ring
      · simp
    · simp

namespace Alt.DirectDeriv

/-- 条件は 1/2 ≤ a ≤ 1，b = √(1 - a²) と同値。 -/
theorem cond_iff_sqrt (a b : ℝ) : Cond a b ↔ a ∈ Set.Icc (1 / 2) 1 ∧ b = √(1 - a ^ 2) := by
  constructor
  · rintro ⟨ha, hb, hd⟩
    have h := dist_P_Q_sq a b
    rw [hd] at h
    refine ⟨⟨ha, by nlinarith⟩, ?_⟩
    rw [← sqrt_sq hb]
    congr 1
    linarith
  · rintro ⟨⟨ha1, ha2⟩, rfl⟩
    have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith
    refine ⟨ha1, sqrt_nonneg _, ?_⟩
    have h := dist_P_Q_sq a √(1 - a ^ 2)
    rw [sq_sqrt h1] at h
    nlinarith [dist_nonneg (x := P a) (y := Q √(1 - a ^ 2))]

/-- 0 < a < 1 のとき，g(a) = √(1 - a²)(1 - 1/(2a)) の導関数は (1 - 2a³)/(2a²√(1 - a²))。 -/
theorem hasDerivAt_g {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (fun a => √(1 - a ^ 2) * (1 - 1 / (2 * a)))
      ((1 - 2 * a ^ 3) / (2 * a ^ 2 * √(1 - a ^ 2))) a := by
  have hu : 0 < 1 - a ^ 2 := by nlinarith
  have hr := sqrt_pos.2 hu
  have hr2 := sq_sqrt hu.le
  have h1 := ((hasDerivAt_pow 2 a).const_sub 1).sqrt hu.ne'
  have h2 := (((hasDerivAt_id a).const_mul 2).inv (mul_ne_zero two_ne_zero ha0.ne')).const_sub 1
  have h := h1.mul h2
  simp only [one_div]
  convert h using 1
  · funext y
    simp
  simp only [id, Pi.inv_apply]
  norm_num
  field_simp
  linear_combination -hr2

/-- g は 1/2 ≤ a ≤ 1 で連続。 -/
theorem continuousOn_g :
    ContinuousOn (fun a => √(1 - a ^ 2) * (1 - 1 / (2 * a))) (Set.Icc (1 / 2) 1) := by
  apply ContinuousOn.mul (by fun_prop)
  apply continuousOn_const.sub
  apply continuousOn_const.div (by fun_prop)
  intro a ha
  have : (0 : ℝ) < a := by linarith [ha.1]
  positivity

/-- g は 1/2 ≤ a ≤ 2^(-1/3) で増加する。 -/
theorem strictMonoOn_g :
    StrictMonoOn (fun a => √(1 - a ^ 2) * (1 - 1 / (2 * a)))
      (Set.Icc (1 / 2) (2 ^ (-(1 / 3) : ℝ))) := by
  have h1 : (2 : ℝ) ^ (-(1 / 3) : ℝ) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h3 : ((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 3 = 1 / 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact continuousOn_g.mono (Set.Icc_subset_Icc_right h1.le)
  · intro a ha
    rw [interior_Icc] at ha
    have ha0 : 0 < a := by linarith [ha.1]
    rw [(hasDerivAt_g ha0 (ha.2.trans h1)).deriv]
    have : a ^ 3 < ((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 3 := pow_lt_pow_left₀ ha.2 ha0.le (by norm_num)
    have : 0 < √(1 - a ^ 2) := sqrt_pos.2 (by nlinarith [ha.2.trans h1])
    apply div_pos (by linarith)
    positivity

/-- g は 2^(-1/3) ≤ a ≤ 1 で減少する。 -/
theorem strictAntiOn_g :
    StrictAntiOn (fun a => √(1 - a ^ 2) * (1 - 1 / (2 * a)))
      (Set.Icc (2 ^ (-(1 / 3) : ℝ)) 1) := by
  have h2 : 1 / 2 < (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by norm_num]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h3 : ((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 3 = 1 / 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact continuousOn_g.mono (Set.Icc_subset_Icc_left h2.le)
  · intro a ha
    rw [interior_Icc] at ha
    have ha0 : 0 < a := by linarith [ha.1]
    rw [(hasDerivAt_g ha0 ha.2).deriv]
    have : ((2 : ℝ) ^ (-(1 / 3) : ℝ)) ^ 3 < a ^ 3 :=
      pow_lt_pow_left₀ ha.1 (by linarith) (by norm_num)
    have : 0 < √(1 - a ^ 2) := sqrt_pos.2 (by nlinarith [ha.2])
    apply div_neg_of_neg_of_pos (by linarith)
    positivity

/-- 最大値 g(2^(-1/3)) = (1 - 2^(-2/3))^(3/2)。 -/
theorem g_max :
    √(1 - (2 ^ (-(1 / 3) : ℝ)) ^ 2) * (1 - 1 / (2 * 2 ^ (-(1 / 3) : ℝ))) =
      (1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ) := by
  set t : ℝ := 2 ^ (-(1 / 3) : ℝ) with ht
  have h1 : t < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hpos : 0 < t := by positivity
  have h3 : t ^ 3 = 1 / 2 := by
    rw [ht, ← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  have h2 : (2 : ℝ) ^ (-(2 / 3) : ℝ) = t ^ 2 := by
    rw [ht, ← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  have hu : 0 ≤ 1 - t ^ 2 := by nlinarith
  -- t³ = 1/2 より 1/(2t) = t² なので，g(t) = √(1 - t²)(1 - t²)
  have hinv : 1 / (2 * t) = t ^ 2 := by
    field_simp
    linarith
  rw [hinv, h2]
  conv_rhs => rw [← sq_sqrt hu, ← rpow_natCast, ← rpow_mul (sqrt_nonneg _)]
  conv_lhs => rw [← sq_sqrt hu]
  norm_num
  ring

/-- (2) 別解（a の関数の微分）：線分 PQ と直線 y = 1/2 との共有点の x 座標が動く範囲は
0 ≤ x ≤ (1 - 2^(-2/3))^(3/2)。 -/
theorem part2 (x : ℝ) :
    (∃ a b X, Cond a b ∧ X ∈ segment ℝ (P a) (Q b) ∩ line ∧ X 0 = x) ↔
      x ∈ Set.Icc 0 ((1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ)) := by
  have h1 : (2 : ℝ) ^ (-(1 / 3) : ℝ) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 : 1 / 2 < (2 : ℝ) ^ (-(1 / 3) : ℝ) := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by norm_num]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  -- g(1/2) = g(1) = 0
  have hg0 : √(1 - (1 / 2 : ℝ) ^ 2) * (1 - 1 / (2 * (1 / 2))) = 0 := by norm_num
  have hg1 : √(1 - (1 : ℝ) ^ 2) * (1 - 1 / (2 * 1)) = 0 := by norm_num
  constructor
  · rintro ⟨a, b, X, hab, hX, rfl⟩
    obtain ⟨⟨ha1, ha2⟩, hb⟩ := (cond_iff_sqrt a b).1 hab
    rw [(mem_segment_inter_line_iff ha1).1 hX |>.1, hb, ← g_max]
    rcases le_total a (2 ^ (-(1 / 3) : ℝ)) with h | h
    · have hm := strictMonoOn_g.monotoneOn
      constructor
      · rw [← hg0]
        exact hm ⟨le_rfl, h2.le⟩ ⟨ha1, h⟩ ha1
      · exact hm ⟨ha1, h⟩ ⟨h2.le, le_rfl⟩ h
    · have hm := strictAntiOn_g.antitoneOn
      constructor
      · rw [← hg1]
        exact hm ⟨h, ha2⟩ ⟨h1.le, le_rfl⟩ ha2
      · exact hm ⟨le_rfl, h1.le⟩ ⟨h, ha2⟩ h
  · intro hx
    -- g は連続で，1/2 で 0，2^(-1/3) で最大値をとるので，その間の値をすべてとる
    rw [← hg0, ← g_max] at hx
    obtain ⟨a, ha, rfl⟩ := intermediate_value_Icc h2.le
      (continuousOn_g.mono (Set.Icc_subset_Icc_right h1.le)) hx
    have hab := (cond_iff_sqrt a √(1 - a ^ 2)).2 ⟨⟨ha.1, ha.2.trans h1.le⟩, rfl⟩
    refine ⟨a, √(1 - a ^ 2), !₂[√(1 - a ^ 2) * (1 - 1 / (2 * a)), 1 / 2], hab,
      (mem_segment_inter_line_iff ha.1).2 ⟨by simp, by simp⟩, by simp⟩

end Alt.DirectDeriv

end NyushiMath.Hokkaido.Y2025.LateScience.Problem02
