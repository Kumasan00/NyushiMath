module

public import Mathlib
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 電気通信大学 2026年度入試 情報理工学域 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/InfoEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.InfoEng.Problem01

open MeasureTheory Set Real

/-- f(x) = 3 sin 2x + 2 sin 3x。 -/
noncomputable def f (x : ℝ) : ℝ := 3 * sin (2 * x) + 2 * sin (3 * x)

/-- f'(x) = 6 cos 2x + 6 cos 3x = 12 cos(5x/2) cos(x/2)（和積の公式）。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (12 * cos (5 * x / 2) * cos (x / 2)) x := by
  have h₂ := (((hasDerivAt_id x).const_mul 2).sin).const_mul 3
  have h₃ := (((hasDerivAt_id x).const_mul 3).sin).const_mul 2
  refine (h₂.add h₃).congr_deriv ?_
  have h := cos_add_cos (3 * x) (2 * x)
  rw [show (3 * x + 2 * x) / 2 = 5 * x / 2 by ring, show (3 * x - 2 * x) / 2 = x / 2 by ring] at h
  simp only [id_eq]
  linear_combination 6 * h

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- 0 < x < π では cos(x/2) > 0。 -/
theorem cos_half_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < π) : 0 < cos (x / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- 増減表：0 < x < π/5 で f'(x) > 0 だから，f は [0, π/5] で増加する。 -/
theorem strictMonoOn_left : StrictMonoOn f (Icc 0 (π / 5)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_f.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f x).deriv]
  have := cos_pos_of_mem_Ioo (x := 5 * x / 2) ⟨by linarith [hx.1, pi_pos], by linarith [hx.2]⟩
  have := cos_half_pos hx.1 (by linarith [hx.2, pi_pos])
  positivity

/-- 増減表：π/5 < x < 3π/5 で f'(x) < 0 だから，f は [π/5, 3π/5] で減少する。 -/
theorem strictAntiOn_mid : StrictAntiOn f (Icc (π / 5) (3 * π / 5)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f x).deriv]
  have := cos_neg_of_pi_div_two_lt_of_lt (x := 5 * x / 2) (by linarith [hx.1])
    (by linarith [hx.2])
  have := cos_half_pos (x := x) (by linarith [hx.1, pi_pos]) (by linarith [hx.2, pi_pos])
  exact mul_neg_of_neg_of_pos (by linarith) this

/-- 増減表：3π/5 < x < π で f'(x) > 0 だから，f は [3π/5, π] で増加する。 -/
theorem strictMonoOn_right : StrictMonoOn f (Icc (3 * π / 5) π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_f.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_f x).deriv]
  have h : 0 < cos (5 * x / 2) := by
    rw [← cos_sub_two_pi]
    exact cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2, pi_pos]⟩
  have := cos_half_pos (x := x) (by linarith [hx.1, pi_pos]) hx.2
  positivity

/-- (i) 0 < x < π の範囲で f(x) が極大値をとる x は x₁ = π/5 だけ，極小値をとる x は
x₂ = 3π/5 だけである。 -/
theorem part1 :
    {x | x ∈ Ioo 0 π ∧ IsLocalMax f x} = {π / 5} ∧
      {x | x ∈ Ioo 0 π ∧ IsLocalMin f x} = {3 * π / 5} := by
  have hπ := pi_pos
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨⟨h₀, h₁⟩, hx⟩
    rcases lt_or_ge x (π / 5) with h | h
    · exact absurd hx (NyushiMath.not_isLocalMax_of_strictMonoOn ⟨h₀.le, h⟩ strictMonoOn_left)
    rcases h.eq_or_lt with h | h
    · exact h.symm
    rcases le_or_gt x (3 * π / 5) with h' | h'
    · exact absurd hx (NyushiMath.not_isLocalMax_of_strictAntiOn ⟨h, h'⟩ strictAntiOn_mid)
    · exact absurd hx (NyushiMath.not_isLocalMax_of_strictMonoOn ⟨h'.le, h₁⟩ strictMonoOn_right)
  · rintro x rfl
    exact ⟨⟨by linarith, by linarith⟩, isLocalMax_of_mono_anti (by linarith) (by linarith)
      (strictMonoOn_left.monotoneOn.mono Ioc_subset_Icc_self)
      (strictAntiOn_mid.antitoneOn.mono Ico_subset_Icc_self)⟩
  · rintro x ⟨⟨h₀, h₁⟩, hx⟩
    rcases le_or_gt x (π / 5) with h | h
    · exact absurd hx (NyushiMath.not_isLocalMin_of_strictMonoOn ⟨h₀, h⟩ strictMonoOn_left)
    rcases lt_or_ge x (3 * π / 5) with h' | h'
    · exact absurd hx (NyushiMath.not_isLocalMin_of_strictAntiOn ⟨h.le, h'⟩ strictAntiOn_mid)
    rcases h'.eq_or_lt with h' | h'
    · exact h'.symm
    · exact absurd hx (NyushiMath.not_isLocalMin_of_strictMonoOn ⟨h', h₁.le⟩ strictMonoOn_right)
  · rintro x rfl
    exact ⟨⟨by linarith, by linarith⟩, isLocalMin_of_anti_mono (by linarith) (by linarith)
      (strictAntiOn_mid.antitoneOn.mono Ioc_subset_Icc_self)
      (strictMonoOn_right.monotoneOn.mono Ico_subset_Icc_self)⟩

/-- 2倍角・3倍角の公式より f(x) = 2 sin x (4 cos x - 1)(cos x + 1)。 -/
theorem f_eq_mul (x : ℝ) : f x = 2 * sin x * (4 * cos x - 1) * (cos x + 1) := by
  rw [f, sin_two_mul, sin_three_mul]
  linear_combination (-8 * sin x) * sin_sq_add_cos_sq x

/-- 0 < x < π の範囲で f(x) = 0 を満たす x が存在する。 -/
theorem exists_alpha : ∃ α ∈ Ioo 0 π, f α = 0 := by
  refine ⟨arccos (1 / 4), ⟨arccos_pos.2 (by norm_num), arccos_lt_pi.2 (by norm_num)⟩, ?_⟩
  rw [f_eq_mul, cos_arccos (by norm_num) (by norm_num)]
  ring

/-- (ii) 0 < x < π の範囲で f(x) = 0 を満たす x の値を α とすると，cos α = 1/4。 -/
theorem part2 (α : ℝ) (hα : α ∈ Ioo 0 π) (hfα : f α = 0) : cos α = 1 / 4 := by
  have hs : 0 < sin α := sin_pos_of_mem_Ioo hα
  have hc : 0 < cos α + 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi hα.1.le le_rfl hα.2
    rw [cos_pi] at this
    linarith
  rw [f_eq_mul] at hfα
  have := (mul_eq_zero.1 ((mul_eq_zero.1 hfα).resolve_right hc.ne')).resolve_left (by positivity)
  linarith

/-- (iii) 0 < x < π の範囲で曲線 y = f(x) と y = 3 sin 2x の交点のうち x 座標が最も小さいものの
x 座標は β = π/3。 -/
theorem part3 : IsLeast {x | x ∈ Ioo 0 π ∧ f x = 3 * sin (2 * x)} (π / 3) := by
  have hπ := pi_pos
  constructor
  · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [f, show 3 * (π / 3) = π by ring, sin_pi]
    ring
  · rintro x ⟨⟨h₀, _⟩, hx⟩
    by_contra! h
    -- 0 < x < π/3 では sin 3x > 0 だから交点はない
    have : 0 < sin (3 * x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [f] at hx
    linarith

/-- sin(5π/3) = -√3/2 を 5 · (π/3) の形で書いたもの。 -/
theorem sin_five_mul_pi_div_three : sin (5 * (π / 3)) = -(√3 / 2) := by
  rw [← mul_div_assoc, NyushiMath.sin_five_pi_div_three]

/-- 積和の公式：sin 2x sin 3x = (cos x - cos 5x)/2。 -/
theorem sin_mul_sin_eq (x : ℝ) : sin (2 * x) * sin (3 * x) = (cos x - cos (5 * x)) / 2 := by
  have h₁ := cos_sub (3 * x) (2 * x)
  have h₂ := cos_add (3 * x) (2 * x)
  rw [show 3 * x - 2 * x = x by ring] at h₁
  rw [show 3 * x + 2 * x = 5 * x by ring] at h₂
  linear_combination (h₂ - h₁) / 2

/-- (iv) I = ∫₀^β sin 2x sin 3x dx = 3√3/10（(iii) の答え β = π/3 を代入）。 -/
theorem part4 : ∫ x in 0..π / 3, sin (2 * x) * sin (3 * x) = 3 * √3 / 10 := by
  simp only [sin_mul_sin_eq]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_cos,
    intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) (by norm_num), integral_cos,
    sin_five_mul_pi_div_three, sin_pi_div_three, mul_zero, sin_zero, smul_eq_mul]
  ring

/-- 0 ≤ x ≤ β の範囲で曲線 y = f(x) と y = 3 sin 2x で囲まれた領域 D（(iii) の答え β = π/3 を
代入）：0 ≤ x ≤ π/3 の範囲で，y = 3 sin 2x と y = f(x) の間にある点全体。 -/
def D : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 (π / 3) ∧ p.2 ∈ uIcc (3 * sin (2 * p.1)) (f p.1)}

/-- D を x 軸のまわりに1回転してできる立体：D の点 (x, y) を x 軸のまわりに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 0 ≤ x ≤ π/3 では 3 sin 2x ≥ 0（0 ≤ 2x ≤ π）。 -/
theorem three_mul_sin_nonneg {x : ℝ} (hx : x ∈ Icc 0 (π / 3)) : 0 ≤ 3 * sin (2 * x) := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := 2 * x) (by linarith [hx.1])
    (by linarith [hx.2, pi_pos])
  positivity

/-- 0 ≤ x ≤ π/3 では f(x) - 3 sin 2x = 2 sin 3x ≥ 0（0 ≤ 3x ≤ π）。 -/
theorem three_mul_sin_le_f {x : ℝ} (hx : x ∈ Icc 0 (π / 3)) : 3 * sin (2 * x) ≤ f x := by
  have := sin_nonneg_of_nonneg_of_le_pi (x := 3 * x) (by linarith [hx.1]) (by linarith [hx.2])
  rw [f]
  linarith

/-- D は 0 ≤ x ≤ π/3，3 sin 2x ≤ y ≤ f(x) の部分。 -/
theorem D_eq : D = {p | p.1 ∈ Icc 0 (π / 3) ∧ p.2 ∈ Icc (3 * sin (2 * p.1)) (f p.1)} := by
  ext p
  exact and_congr_right fun hp ↦ by rw [uIcc_of_le (three_mul_sin_le_f hp)]

/-- 立体の体積は π∫₀^{π/3} (f(x)² - (3 sin 2x)²) dx。 -/
theorem volume_solid_eq_integral :
    (volume solid).toReal = π * ∫ x in 0..π / 3, (f x ^ 2 - (3 * sin (2 * x)) ^ 2) := by
  have h := NyushiMath.solid_of_revolution_Icc_eq_of_nonneg (f := f)
    (g := fun x ↦ 3 * sin (2 * x)) (a := 0) (b := π / 3)
    (fun _ ↦ three_mul_sin_nonneg) (fun _ ↦ three_mul_sin_le_f)
  rw [solid, D_eq, h]
  exact NyushiMath.volume_solid_of_revolution continuous_f.continuousOn (by fun_prop)
    (by positivity) (fun _ ↦ three_mul_sin_nonneg) (fun _ ↦ three_mul_sin_le_f)

/-- 半角の公式より ∫₀^{π/3} sin² 3x dx = ∫₀^{π/3} (1 - cos 6x)/2 dx = π/6。 -/
theorem integral_sin_three_mul_sq : ∫ x in 0..π / 3, sin (3 * x) ^ 2 = π / 6 := by
  have h (x : ℝ) : sin (3 * x) ^ 2 = (1 - cos (6 * x)) / 2 := by
    rw [sin_sq_eq_half_sub, show 2 * (3 * x) = 6 * x by ring]
    ring
  simp only [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) (by norm_num), integral_cos,
    show 6 * (π / 3) = 2 * π by ring, sin_two_pi, mul_zero, sin_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- (v) D を x 軸のまわりに1回転してできる立体の体積は V = π(2π/3 + 18√3/5)。 -/
theorem part5 : (volume solid).toReal = π * (2 * π / 3 + 18 * √3 / 5) := by
  have h (x : ℝ) : f x ^ 2 - (3 * sin (2 * x)) ^ 2 =
      12 * (sin (2 * x) * sin (3 * x)) + 4 * sin (3 * x) ^ 2 := by
    rw [f]
    ring
  rw [volume_solid_eq_integral]
  simp only [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, part4, integral_sin_three_mul_sq]
  ring

/-! ### 別解 -/

namespace Alt.SecondDeriv

/-- 0 < x < π で f'(x) = 0 となるのは x = π/5，3π/5 のときだけ（cos(5x/2) = 0，0 < 5x/2 < 5π/2）。 -/
theorem eq_or_eq_of_deriv_eq_zero {x : ℝ} (hx : x ∈ Ioo 0 π) (h : deriv f x = 0) :
    x = π / 5 ∨ x = 3 * π / 5 := by
  have hπ := pi_pos
  rw [(hasDerivAt_f x).deriv] at h
  have hc : cos (5 * x / 2) = 0 := by
    simpa [(cos_half_pos hx.1 hx.2).ne'] using h
  obtain ⟨n, hn⟩ := cos_eq_zero_iff.1 hc
  have h₀ : (-1 : ℝ) < n := by nlinarith [hx.1]
  have h₁ : (n : ℝ) < 2 := by nlinarith [hx.2]
  have h₀' : -1 < n := by exact_mod_cast h₀
  have h₁' : n < 2 := by exact_mod_cast h₁
  obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
  · left
    push_cast at hn
    linarith
  · right
    push_cast at hn
    linarith

/-- f'(x) = 6 cos 2x + 6 cos 3x。 -/
theorem deriv_f : deriv f = fun x ↦ 6 * cos (2 * x) + 6 * cos (3 * x) := by
  ext x
  rw [(hasDerivAt_f x).deriv]
  have h := cos_add_cos (3 * x) (2 * x)
  rw [show (3 * x + 2 * x) / 2 = 5 * x / 2 by ring, show (3 * x - 2 * x) / 2 = x / 2 by ring] at h
  linear_combination -6 * h

/-- f''(x) = -12 sin 2x - 18 sin 3x。 -/
theorem deriv_deriv_f (x : ℝ) : deriv (deriv f) x = -12 * sin (2 * x) - 18 * sin (3 * x) := by
  rw [deriv_f]
  have h₂ := (((hasDerivAt_id x).const_mul 2).cos).const_mul 6
  have h₃ := (((hasDerivAt_id x).const_mul 3).cos).const_mul 6
  refine ((h₂.add h₃).congr_deriv ?_).deriv
  simp only [id_eq]
  ring

/-- f'(π/5) = 0，f''(π/5) < 0（0 < 2π/5 < 3π/5 < π）。 -/
theorem deriv_pi_div_five : deriv f (π / 5) = 0 ∧ deriv (deriv f) (π / 5) < 0 := by
  have hπ := pi_pos
  constructor
  · rw [(hasDerivAt_f _).deriv, show 5 * (π / 5) / 2 = π / 2 by ring, cos_pi_div_two]
    ring
  · have h₂ := sin_pos_of_pos_of_lt_pi (x := 2 * (π / 5)) (by linarith) (by linarith)
    have h₃ := sin_pos_of_pos_of_lt_pi (x := 3 * (π / 5)) (by linarith) (by linarith)
    rw [deriv_deriv_f]
    linarith

/-- f'(3π/5) = 0，f''(3π/5) > 0（π < 6π/5 < 9π/5 < 2π）。 -/
theorem deriv_three_pi_div_five :
    deriv f (3 * π / 5) = 0 ∧ 0 < deriv (deriv f) (3 * π / 5) := by
  have hπ := pi_pos
  constructor
  · rw [(hasDerivAt_f _).deriv, show 5 * (3 * π / 5) / 2 = 3 * π / 2 by ring,
      NyushiMath.cos_three_pi_div_two]
    ring
  · have h₂ := sin_neg_of_neg_of_neg_pi_lt (x := 2 * (3 * π / 5) - 2 * π) (by linarith)
      (by linarith)
    have h₃ := sin_neg_of_neg_of_neg_pi_lt (x := 3 * (3 * π / 5) - 2 * π) (by linarith)
      (by linarith)
    rw [sin_sub_two_pi] at h₂ h₃
    rw [deriv_deriv_f]
    linarith

/-- f''(a) ≠ 0 ならば，f は x = a で極大かつ極小にはならない（極大かつ極小なら f は a の近くで
定数だから f''(a) = 0）。 -/
theorem not_isLocalMin_and_isLocalMax {a : ℝ} (h : deriv (deriv f) a ≠ 0) :
    ¬(IsLocalMin f a ∧ IsLocalMax f a) := by
  rintro ⟨h₁, h₂⟩
  have hc : f =ᶠ[nhds a] fun _ ↦ f a := by
    filter_upwards [h₁, h₂] with x hx₁ hx₂ using le_antisymm hx₂ hx₁
  exact h (by simpa using hc.deriv.deriv_eq)

/-- (i) 別解（第2次導関数）：極値をとる点では f'(x) = 0 だから x = π/5，3π/5 に限られ，f'' の符号から
x = π/5 で極大，x = 3π/5 で極小。 -/
theorem part1 :
    {x | x ∈ Ioo 0 π ∧ IsLocalMax f x} = {π / 5} ∧
      {x | x ∈ Ioo 0 π ∧ IsLocalMin f x} = {3 * π / 5} := by
  have hπ := pi_pos
  obtain ⟨h₁, h₁'⟩ := deriv_pi_div_five
  obtain ⟨h₂, h₂'⟩ := deriv_three_pi_div_five
  have hmax := isLocalMax_of_deriv_deriv_neg h₁' h₁ continuous_f.continuousAt
  have hmin := isLocalMin_of_deriv_deriv_pos h₂' h₂ continuous_f.continuousAt
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx, hm⟩
    rcases eq_or_eq_of_deriv_eq_zero hx hm.deriv_eq_zero with rfl | rfl
    · rfl
    · exact absurd ⟨hmin, hm⟩ (not_isLocalMin_and_isLocalMax h₂'.ne')
  · rintro x rfl
    exact ⟨⟨by linarith, by linarith⟩, hmax⟩
  · rintro x ⟨hx, hm⟩
    rcases eq_or_eq_of_deriv_eq_zero hx hm.deriv_eq_zero with rfl | rfl
    · exact absurd ⟨hm, hmax⟩ (not_isLocalMin_and_isLocalMax h₁'.ne)
    · rfl
  · rintro x rfl
    exact ⟨⟨by linarith, by linarith⟩, hmin⟩

end Alt.SecondDeriv

namespace Alt.Substitution

/-- 2倍角・3倍角の公式より sin 2x sin 3x = (6 sin² x - 8 sin⁴ x) cos x。 -/
theorem sin_mul_sin_eq (x : ℝ) :
    sin (2 * x) * sin (3 * x) = (6 * sin x ^ 2 - 8 * sin x ^ 4) * cos x := by
  rw [sin_two_mul, sin_three_mul]
  ring

/-- (iv) 別解（置換積分）：t = sin x とおくと I = ∫₀^{√3/2} (6t² - 8t⁴) dt = 3√3/10。 -/
theorem part4 : ∫ x in 0..π / 3, sin (2 * x) * sin (3 * x) = 3 * √3 / 10 := by
  simp only [sin_mul_sin_eq]
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 3) (f := sin) (f' := cos)
    (g := fun t ↦ 6 * t ^ 2 - 8 * t ^ 4) (fun x _ ↦ hasDerivAt_sin x) (by fun_prop) (by fun_prop)
  simp only [Function.comp_apply] at h
  rw [h, sin_zero, sin_pi_div_three, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  linear_combination (√3 / 4 - √3 * (√3 ^ 2 + 3) / 20) * h3

end Alt.Substitution

end NyushiMath.UEC.Y2026.InfoEng.Problem01
