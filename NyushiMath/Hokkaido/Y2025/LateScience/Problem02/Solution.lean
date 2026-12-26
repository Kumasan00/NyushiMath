module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Graph
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.MeanInequality
import NyushiMath.Lib.Trigonometric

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
  have hle : ∀ θ ∈ D, f θ ≤ f θ₀ :=
    fun _ hθ ↦ isMaxOn_Icc_of_mono_anti hmono.monotoneOn hanti.antitoneOn hθ
  -- 最小値は両端でとり，それ以外では 0 より大きい
  have hpos : ∀ θ ∈ D, θ ≠ π / 6 → θ ≠ π / 2 → 0 < f θ := by
    rintro θ ⟨h1, h2⟩ hne1 hne2
    have := NyushiMath.min_lt_of_strictMonoOn_of_strictAntiOn hmono hanti
      ⟨lt_of_le_of_ne h1 (Ne.symm hne1), lt_of_le_of_ne h2 hne2⟩
    rwa [f_pi_div_six, f_pi_div_two, min_self] at this
  have hnonneg : ∀ θ ∈ D, 0 ≤ f θ := fun θ hθ ↦ by
    have := NyushiMath.min_le_of_monotoneOn_of_antitoneOn hmono.monotoneOn hanti.antitoneOn hθ
    rwa [f_pi_div_six, f_pi_div_two, min_self] at this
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
  rw [NyushiMath.dist_sq_eq_fin_two]
  simp [P, Q]
  ring

/-- 条件は a = sin θ，b = cos θ（π/6 ≤ θ ≤ π/2）と置けることと同値。 -/
theorem cond_iff (a b : ℝ) : Cond a b ↔ ∃ θ ∈ D, a = sin θ ∧ b = cos θ := by
  constructor
  · rintro ⟨ha, hb, hd⟩
    have h := dist_P_Q_sq a b
    rw [hd] at h
    have ha1 : a ≤ 1 := by nlinarith
    obtain ⟨θ, hθ, hbθ, haθ⟩ := NyushiMath.exists_cos_sin_mem_Icc_of_cos_nonneg (x := b) (y := a)
      (α := π / 6) (β := π / 2) (by linarith) hb (by linarith [pi_pos]) (by linarith [pi_pos])
      le_rfl (by rwa [sin_pi_div_six]) (by rwa [sin_pi_div_two])
    exact ⟨θ, hθ, haθ, hbθ⟩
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
  -- 線分 PQ は，直線 x = -(b/a)y + b の y 座標が 0 と a の間にある部分
  rw [NyushiMath.segment_eq_of_fst_eq_fin_two (m := -(b / a)) (k := b)
    (by simp [P]; field_simp; ring) (by simp [Q]), Set.mem_inter_iff, Set.mem_ofPred_eq, line,
    Set.mem_ofPred_eq]
  simp only [P, Q, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨-, h0⟩, h1⟩
    refine ⟨?_, h1⟩
    rw [h0, h1]
    field_simp
    ring
  · rintro ⟨h0, h1⟩
    refine ⟨⟨?_, ?_⟩, h1⟩
    · rw [h1, Set.uIcc_of_ge (by linarith)]
      exact ⟨by norm_num, ha⟩
    · rw [h0, h1]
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
  -- g(1/2) = 0
  have hg0 : √(1 - (1 / 2 : ℝ) ^ 2) * (1 - 1 / (2 * (1 / 2))) = 0 := by norm_num
  constructor
  · rintro ⟨a, b, X, hab, hX, rfl⟩
    obtain ⟨⟨ha1, ha2⟩, hb⟩ := (cond_iff_sqrt a b).1 hab
    rw [(mem_segment_inter_line_iff ha1).1 hX |>.1, hb, ← g_max]
    -- √(1 - a²) ≥ 0，1 - 1/(2a) ≥ 0 より g(a) ≥ 0。最大値は増減表から
    refine ⟨mul_nonneg (sqrt_nonneg _) ?_,
      isMaxOn_Icc_of_mono_anti strictMonoOn_g.monotoneOn strictAntiOn_g.antitoneOn ⟨ha1, ha2⟩⟩
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  · intro hx
    -- g は連続で，1/2 で 0，2^(-1/3) で最大値をとるので，その間の値をすべてとる
    rw [← hg0, ← g_max] at hx
    obtain ⟨a, ha, rfl⟩ := intermediate_value_Icc h2.le
      (continuousOn_g.mono (Set.Icc_subset_Icc_right h1.le)) hx
    have hab := (cond_iff_sqrt a √(1 - a ^ 2)).2 ⟨⟨ha.1, ha.2.trans h1.le⟩, rfl⟩
    refine ⟨a, √(1 - a ^ 2), !₂[√(1 - a ^ 2) * (1 - 1 / (2 * a)), 1 / 2], hab,
      (mem_segment_inter_line_iff ha.1).2 ⟨by simp, by simp⟩, by simp⟩

end Alt.DirectDeriv

namespace Alt.AMGM

/-- c, p ≥ 0 のとき，c²，p，p の相加平均と相乗平均の関係より (cp)^(2/3) ≤ (c² + 2p)/3。 -/
theorem mul_rpow_le {c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) :
    (c * p) ^ (2 / 3 : ℝ) ≤ (c ^ 2 + 2 * p) / 3 := by
  have h := NyushiMath.mul_mul_le_add_add_div_three_pow (sq_nonneg c) hp hp
  have h0 : 0 ≤ (c ^ 2 + p + p) / 3 := by positivity
  calc (c * p) ^ (2 / 3 : ℝ) = (c ^ 2 * p * p) ^ (1 / 3 : ℝ) := by
        rw [show c ^ 2 * p * p = (c * p) ^ 2 by ring, ← rpow_natCast, ← rpow_mul (by positivity)]
        norm_num
    _ ≤ (((c ^ 2 + p + p) / 3) ^ 3) ^ (1 / 3 : ℝ) :=
        rpow_le_rpow (by positivity) h (by norm_num)
    _ = (c ^ 2 + 2 * p) / 3 := by
        rw [← rpow_natCast, ← rpow_mul h0]
        norm_num
        ring

/-- θ ∈ D で cos θ ≥ 0，1 - 1/(2 sin θ) ≥ 0（sin θ ≥ 1/2）。 -/
theorem nonneg_of_mem_D {θ : ℝ} (hθ : θ ∈ D) : 0 ≤ cos θ ∧ 0 ≤ 1 - 1 / (2 * sin θ) := by
  have hs := sin_pos_of_mem_D hθ
  refine ⟨cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩, ?_⟩
  have h : 1 / 2 ≤ sin θ := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ.2 hθ.1
  rw [sub_nonneg, div_le_one (by positivity)]
  linarith

/-- c = cos θ，s = sin θ，q = 1/(2s)，p = 1 - q とおくと f(θ) = cp，1/2 = sq。
(cp)^(2/3) ≤ (c² + 2p)/3 と (sq)^(2/3) ≤ (s² + 2q)/3 の和をとり，c² + s² = 1，p + q = 1 より
f(θ)^(2/3) + 2^(-2/3) ≤ 1。 -/
theorem f_rpow_add_le {θ : ℝ} (hθ : θ ∈ D) :
    f θ ^ (2 / 3 : ℝ) + 2 ^ (-(2 / 3) : ℝ) ≤ 1 := by
  have hs := sin_pos_of_mem_D hθ
  obtain ⟨hc, hp⟩ := nonneg_of_mem_D hθ
  have h₁ := mul_rpow_le hc hp
  have h₂ := mul_rpow_le hs.le (by positivity : 0 ≤ 1 / (2 * sin θ))
  rw [x_eq_f] at h₁
  rw [show sin θ * (1 / (2 * sin θ)) = 2⁻¹ by field_simp, inv_rpow (by norm_num),
    ← rpow_neg (by norm_num)] at h₂
  linarith [sin_sq_add_cos_sq θ]

/-- θ ∈ D で f(θ) = cos θ (1 - 1/(2 sin θ)) ≥ 0。 -/
theorem f_nonneg {θ : ℝ} (hθ : θ ∈ D) : 0 ≤ f θ := by
  rw [← x_eq_f]
  exact mul_nonneg (nonneg_of_mem_D hθ).1 (nonneg_of_mem_D hθ).2

/-- f(θ) ≤ (1 - 2^(-2/3))^(3/2)（`f_rpow_add_le` の両辺を 3/2 乗する）。 -/
theorem f_le {θ : ℝ} (hθ : θ ∈ D) : f θ ≤ (1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ) := by
  have h0 := f_nonneg hθ
  calc f θ = (f θ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [← rpow_mul h0]
        norm_num
    _ ≤ (1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ) :=
        rpow_le_rpow (by positivity) (by linarith [f_rpow_add_le hθ]) (by norm_num)

/-- θ ∈ D で f(θ) = 0 となるのは，cos θ = 0（θ = π/2）または sin θ = 1/2（θ = π/6）のとき。 -/
theorem f_eq_zero_iff {θ : ℝ} (hθ : θ ∈ D) : f θ = 0 ↔ θ = π / 6 ∨ θ = π / 2 := by
  constructor
  · intro h
    have hs := sin_pos_of_mem_D hθ
    rw [← x_eq_f, mul_eq_zero] at h
    rcases h with h | h
    · right
      by_contra hne
      exact (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2.lt_of_ne hne⟩).ne' h
    · left
      rw [sub_eq_zero, eq_div_iff (by positivity)] at h
      refine injOn_sin ⟨by linarith [hθ.1, pi_pos], hθ.2⟩ ⟨by linarith [pi_pos], ?_⟩ ?_
      · linarith [pi_pos]
      · rw [sin_pi_div_six]
        linarith
  · rintro (rfl | rfl)
    · exact f_pi_div_six
    · exact f_pi_div_two

/-- (1) 別解（相加平均と相乗平均の関係）：π/6 ≤ θ ≤ π/2 における f の最大値は
(1 - 2^(-2/3))^(3/2)，最小値は 0 で，最小値をとる θ は π/6，π/2。 -/
theorem part1 :
    IsGreatest (f '' D) ((1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ)) ∧ IsLeast (f '' D) 0 ∧
      {θ | θ ∈ D ∧ IsMinOn f D θ} = {π / 6, π / 2} := by
  have hD6 : π / 6 ∈ D := ⟨le_rfl, by linarith [pi_pos]⟩
  refine ⟨⟨?_, ?_⟩, ⟨⟨π / 6, hD6, f_pi_div_six⟩, ?_⟩, ?_⟩
  · -- 等号は p = c²，q = s²，すなわち sin³θ = 1/2 のとき
    obtain ⟨θ₀, h₀, hs₀⟩ := exists_sin_eq
    exact ⟨θ₀, ⟨h₀.1.le, h₀.2.le⟩, f_theta0 h₀ hs₀⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact f_le hθ
  · rintro _ ⟨θ, hθ, rfl⟩
    exact f_nonneg hθ
  · ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hθ, hmin⟩
      have h := hmin hD6
      simp only [Set.mem_ofPred_eq, f_pi_div_six] at h
      exact (f_eq_zero_iff hθ).1 (le_antisymm h (f_nonneg hθ))
    · intro h
      have hθ : θ ∈ D := by
        rcases h with rfl | rfl
        · exact hD6
        · exact ⟨by linarith [pi_pos], le_rfl⟩
      refine ⟨hθ, fun φ hφ ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, (f_eq_zero_iff hθ).2 h]
      exact f_nonneg hφ

/-- D 上で sin θ ≠ 0 なので f は連続。 -/
theorem continuousOn_f : ContinuousOn f D := by
  unfold f
  exact (continuous_cos.neg.continuousOn.div (by fun_prop)
    fun θ hθ ↦ mul_ne_zero two_ne_zero (sin_pos_of_mem_D hθ).ne').add continuous_cos.continuousOn

/-- (2) 別解（相加平均と相乗平均の関係）：線分 PQ と直線 y = 1/2 との共有点の x 座標が動く範囲は
0 ≤ x ≤ (1 - 2^(-2/3))^(3/2)。 -/
theorem part2 (x : ℝ) :
    (∃ a b X, Cond a b ∧ X ∈ segment ℝ (P a) (Q b) ∩ line ∧ X 0 = x) ↔
      x ∈ Set.Icc 0 ((1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ)) := by
  constructor
  · rintro ⟨a, b, X, hab, hX, rfl⟩
    obtain ⟨θ, hθ, rfl, rfl⟩ := (cond_iff a b).1 hab
    rw [((mem_segment_inter_line_iff hab.1).1 hX).1, x_eq_f]
    exact ⟨f_nonneg hθ, f_le hθ⟩
  · intro hx
    -- f は D で連続で，最小値 0 と最大値をとるので，その間の値をすべてとる
    obtain ⟨θ₀, hθ₀, hfθ₀⟩ := Alt.AMGM.part1.1.1
    obtain ⟨θ₁, hθ₁, hfθ₁⟩ := Alt.AMGM.part1.2.1.1
    rw [← hfθ₀, ← hfθ₁] at hx
    obtain ⟨θ, hθ, rfl⟩ := isPreconnected_Icc.intermediate_value hθ₁ hθ₀ continuousOn_f hx
    have hab := (cond_iff (sin θ) (cos θ)).2 ⟨θ, hθ, rfl, rfl⟩
    exact ⟨sin θ, cos θ, !₂[f θ, 1 / 2], hab,
      (mem_segment_inter_line_iff hab.1).2 ⟨by simp [← x_eq_f], by simp⟩, by simp⟩

end Alt.AMGM

end NyushiMath.Hokkaido.Y2025.LateScience.Problem02
