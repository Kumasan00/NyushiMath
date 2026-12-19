module

public import Mathlib
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 筑波大学 2025年度入試 文理共通 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem06

open MeasureTheory Set Real

/-- f(x) = √x e^{-x²/4}（x ≥ 0。主張では x ≥ 0 の範囲でだけ使う）。 -/
noncomputable def f (x : ℝ) : ℝ := √x * exp (-x ^ 2 / 4)

/-- a = ∫₀⁵ f(x) dx。 -/
noncomputable def a : ℝ := ∫ x in (0 : ℝ)..5, f x

/-- 曲線 y = f(x) - t（x ≥ 0），2直線 x = 0，x = 5，および x 軸で囲まれた図形：
0 ≤ x ≤ 5 の範囲で，x 軸（y = 0）と y = f(x) - t の間にある点全体。 -/
def D (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 5 ∧ p.2 ∈ uIcc 0 (f p.1 - t)}

/-- D を x 軸の周りに1回転させてできる回転体：D の点 (x, y) を x 軸の周りに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D t, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 回転体の体積 V(t)。 -/
noncomputable def V (t : ℝ) : ℝ := (volume (solid t)).toReal

/-! ### (1) f の増減 -/

/-- f は連続（√x，e^{-x²/4} が連続）。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- x > 0 で f'(x) = (1 - x²) e^{-x²/4} / (2√x)。 -/
theorem hasDerivAt_f {x : ℝ} (hx : 0 < x) :
    HasDerivAt f ((1 - x ^ 2) * exp (-x ^ 2 / 4) / (2 * √x)) x := by
  have hs : 0 < √x := sqrt_pos.2 hx
  have h₂ : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 4) (-x / 2) x := by
    convert (hasDerivAt_pow 2 x).const_mul (-1 / 4 : ℝ) using 1
    · funext y
      ring
    · push_cast
      ring
  change HasDerivAt (fun y ↦ √y * exp (-y ^ 2 / 4)) _ x
  convert (hasDerivAt_sqrt hx.ne').mul h₂.exp using 1
  field_simp
  rw [sq_sqrt hx.le]
  ring

/-- 0 ≤ x ≤ 1 で f は増加する（0 < x < 1 で f'(x) > 0）。 -/
theorem monotoneOn_f : MonotoneOn f (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_f.continuousOn
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Icc] at hx
    exact (hasDerivAt_f hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(hasDerivAt_f hx.1).deriv]
    have h₁ : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h₂ : 0 < 2 * √x := mul_pos two_pos (sqrt_pos.2 hx.1)
    exact div_nonneg (mul_nonneg h₁ (exp_pos _).le) h₂.le

/-- x ≥ 1 で f は減少する（x > 1 で f'(x) < 0）。 -/
theorem antitoneOn_f : AntitoneOn f (Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) continuous_f.continuousOn
    (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    exact (hasDerivAt_f (zero_lt_one.trans hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    have hx₁ : 1 < x := hx
    have hx₀ : 0 < x := zero_lt_one.trans hx₁
    rw [(hasDerivAt_f hx₀).deriv]
    have h₁ : 1 - x ^ 2 ≤ 0 := by nlinarith
    have h₂ : 0 < 2 * √x := mul_pos two_pos (sqrt_pos.2 hx₀)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h₁ (exp_pos _).le) h₂.le

/-- f(1) = e^{-1/4}。 -/
theorem f_one : f 1 = exp (-1 / 4) := by
  norm_num [f]

/-- (1) f(x)（x ≥ 0）は最大値をとり，その値は M = e^{-1/4}。 -/
theorem part1 : IsGreatest (f '' Ici 0) (exp (-1 / 4)) := by
  refine ⟨⟨1, by norm_num, f_one⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← f_one]
  rcases le_total x 1 with h | h
  · exact monotoneOn_f ⟨hx, h⟩ ⟨zero_le_one, le_rfl⟩ h
  · exact antitoneOn_f (mem_Ici.2 le_rfl) h h

/-! ### (2) a の評価 -/

/-- ∫₀⁵ √x dx = (2/3)·5√5。 -/
theorem integral_sqrt : ∫ x in (0 : ℝ)..5, √x = 2 / 3 * (5 * √5) := by
  have h : ∫ x in (0 : ℝ)..5, √x = ∫ x in (0 : ℝ)..5, x ^ (1 / 2 : ℝ) :=
    intervalIntegral.integral_congr fun x _ ↦ sqrt_eq_rpow x
  rw [h, integral_rpow (Or.inl (by norm_num)), zero_rpow (by norm_num),
    show (1 / 2 : ℝ) + 1 = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one,
    ← sqrt_eq_rpow]
  ring

/-- f(5) = √5 e^{-25/4}。 -/
theorem f_five : f 5 = √5 * exp (-25 / 4) := by
  norm_num [f]

/-- (2) 0 ≤ x ≤ 5 において e^{-25/4}√x ≤ f(x) であり，(10/3) f(5) ≤ a。 -/
theorem part2 :
    (∀ x ∈ Icc (0 : ℝ) 5, exp (-25 / 4) * √x ≤ f x) ∧ 10 / 3 * f 5 ≤ a := by
  have h₁ : ∀ x ∈ Icc (0 : ℝ) 5, exp (-25 / 4) * √x ≤ f x := by
    intro x hx
    rw [f, mul_comm]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sqrt_nonneg x)
    nlinarith [hx.1, hx.2]
  refine ⟨h₁, ?_⟩
  have h₂ : ∫ x in (0 : ℝ)..5, exp (-25 / 4) * √x ≤ a :=
    intervalIntegral.integral_mono_on (by norm_num)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (continuous_f.intervalIntegrable _ _) h₁
  rw [intervalIntegral.integral_const_mul, integral_sqrt] at h₂
  rw [f_five]
  linarith

/-! ### (3) V(t) の最小値 -/

/-- 回転体の点 (x, y, z) は，0 ≤ x ≤ 5 かつ y² + z² ≤ |f(x) - t|² となる点である
（x 軸からの距離が |f(x) - t| 以下）。 -/
theorem solid_eq (t : ℝ) :
    solid t = {q : ℝ × ℝ × ℝ | q.1 ∈ Icc 0 5 ∧
      (0 : ℝ) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ |f q.1 - t| ^ 2} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp₁, hp₂⟩, θ, rfl⟩
    refine ⟨hp₁, by rw [zero_pow two_ne_zero]; positivity, ?_⟩
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    rcases mem_uIcc.1 hp₂ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact sq_le_sq' (by linarith [abs_nonneg (f p.1 - t)]) (h₂.trans (le_abs_self _))
    · exact sq_le_sq' ((neg_abs_le _).trans h₁) (h₂.trans (abs_nonneg _))
  · rintro ⟨hx, -, hs⟩
    obtain ⟨r, hr₀, hr₂⟩ : ∃ r : ℝ, 0 ≤ r ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = r ^ 2 :=
      ⟨_, sqrt_nonneg _, (sq_sqrt (by positivity)).symm⟩
    have hr₁ : r ≤ |f q.1 - t| :=
      (pow_le_pow_iff_left₀ hr₀ (abs_nonneg _) two_ne_zero).1 (hr₂ ▸ hs)
    rcases le_total 0 (f q.1 - t) with hf | hf
    · obtain ⟨θ, h₁, h₂⟩ := NyushiMath.exists_polar hr₂
      refine ⟨(q.1, r), ⟨hx, mem_uIcc.2 (Or.inl ⟨hr₀, ?_⟩)⟩, θ, by ext <;> simp [h₁, h₂]⟩
      rwa [abs_of_nonneg hf] at hr₁
    · obtain ⟨θ, h₁, h₂⟩ := NyushiMath.exists_polar (x := q.2.1) (y := q.2.2) (t := -r)
        (by rw [neg_sq]; exact hr₂)
      refine ⟨(q.1, -r), ⟨hx, mem_uIcc.2 (Or.inr ⟨?_, by linarith⟩)⟩, θ,
        by ext <;> simp [h₁, h₂]⟩
      rw [abs_of_nonpos hf] at hr₁
      linarith

/-- 回転体の体積の公式より V(t) = π∫₀⁵ (f(x) - t)² dx。 -/
theorem V_eq_integral (t : ℝ) : V t = π * ∫ x in (0 : ℝ)..5, (f x - t) ^ 2 := by
  rw [V, solid_eq, NyushiMath.volume_solid_of_revolution (f := fun x ↦ |f x - t|)
    (g := fun _ ↦ 0) (continuous_f.sub continuous_const).abs continuous_const (by norm_num)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [sq_abs]
  ring

/-- x ≥ 0 で f(x)² = x e^{-x²/2}。 -/
theorem f_sq {x : ℝ} (hx : 0 ≤ x) : f x ^ 2 = x * exp (-x ^ 2 / 2) := by
  rw [f, mul_pow, sq_sqrt hx, sq (exp _), ← exp_add]
  congr 2
  ring

/-- ∫₀⁵ x e^{-x²/2} dx = [-e^{-x²/2}]₀⁵ = 1 - e^{-25/2}。 -/
theorem integral_mul_exp : ∫ x in (0 : ℝ)..5, x * exp (-x ^ 2 / 2) = 1 - exp (-25 / 2) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 5,
      HasDerivAt (fun x ↦ -exp (-x ^ 2 / 2)) (x * exp (-x ^ 2 / 2)) x := by
    intro x _
    have h : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-1 / 2 : ℝ) using 1
      · funext y
        ring
      · push_cast
        ring
    convert h.exp.neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num
  ring

/-- V(t) = π(5t² - 2at + 1 - e^{-25/2})。 -/
theorem V_eq (t : ℝ) : V t = π * (5 * t ^ 2 - 2 * a * t + 1 - exp (-25 / 2)) := by
  have h : ∫ x in (0 : ℝ)..5, (f x - t) ^ 2 =
      ∫ x in (0 : ℝ)..5, (x * exp (-x ^ 2 / 2) - 2 * t * f x + t ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [← f_sq hx.1]
    ring
  have hc := continuous_f
  have hf := hc.intervalIntegrable (μ := volume) 0 5
  rw [V_eq_integral, h, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_mul_exp, intervalIntegral.integral_const, ← a]
  · simp only [sub_zero, smul_eq_mul]
    ring
  · apply Continuous.intervalIntegrable; fun_prop
  · exact hf.const_mul _
  · apply Continuous.intervalIntegrable; fun_prop
  · exact intervalIntegrable_const

/-- V'(t) = 10πt - 2πa。 -/
theorem hasDerivAt_V (t : ℝ) : HasDerivAt V (10 * π * t - 2 * π * a) t := by
  have hV : V = fun t ↦ π * (5 * t ^ 2 - 2 * a * t + 1 - exp (-25 / 2)) := funext V_eq
  rw [hV]
  have h := ((((hasDerivAt_pow 2 t).const_mul 5).sub
    ((hasDerivAt_id t).const_mul (2 * a))).add_const 1).sub_const (exp (-25 / 2)) |>.const_mul π
  convert h using 1
  · funext y
    simp only [Pi.sub_apply, id]
  · norm_num
    ring

/-- a ≤ 5M（f(x) ≤ M を 0 から 5 まで積分）。 -/
theorem a_le : a ≤ 5 * exp (-1 / 4) := by
  have h : a ≤ ∫ _ in (0 : ℝ)..5, exp (-1 / 4) :=
    intervalIntegral.integral_mono_on (by norm_num) (continuous_f.intervalIntegrable _ _)
      intervalIntegrable_const fun x hx ↦ part1.2 ⟨x, hx.1, rfl⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- t = a/5 は (2/3) f(5) ≤ t ≤ M の範囲にある。 -/
theorem a_div_five_mem : a / 5 ∈ Icc (2 / 3 * f 5) (exp (-1 / 4)) :=
  ⟨by linarith [part2.2], by linarith [a_le]⟩

/-- (2/3) f(5) ≤ t ≤ a/5 で V(t) は減少する（V'(t) ≤ 0）。 -/
theorem antitoneOn_V : AntitoneOn V (Icc (2 / 3 * f 5) (a / 5)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t _ ↦ (hasDerivAt_V t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_V t).hasDerivWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have := pi_pos
  nlinarith [ht.2]

/-- a/5 ≤ t ≤ M で V(t) は増加する（V'(t) ≥ 0）。 -/
theorem monotoneOn_V : MonotoneOn V (Icc (a / 5) (exp (-1 / 4))) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t _ ↦ (hasDerivAt_V t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hasDerivAt_V t).hasDerivWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  have := pi_pos
  nlinarith [ht.1]

/-- (3) (2/3) f(5) ≤ t ≤ M（M = e^{-1/4} は (1) の答えを代入）の範囲で，V(t) の最小値は
π(1 - e^{-25/2} - a²/5)。 -/
theorem part3 :
    IsLeast (V '' Icc (2 / 3 * f 5) (exp (-1 / 4))) (π * (1 - exp (-25 / 2) - a ^ 2 / 5)) := by
  have hmem := a_div_five_mem
  refine ⟨⟨a / 5, hmem, by rw [V_eq]; ring⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases le_total t (a / 5) with h | h
  · exact antitoneOn_V ⟨ht.1, h⟩ ⟨hmem.1, le_rfl⟩ h |>.trans_eq' (by rw [V_eq]; ring)
  · exact monotoneOn_V ⟨le_rfl, hmem.2⟩ ⟨h, ht.2⟩ h |>.trans_eq' (by rw [V_eq]; ring)

/-! ### 別解 -/

namespace Alt.ExpIneq

/-- 不等式 eᵘ ≥ 1 + u を u = x² - 1 に使うと x² ≤ e^{x² - 1}。 -/
theorem sq_le_exp (x : ℝ) : x ^ 2 ≤ exp (x ^ 2 - 1) := by
  linarith [add_one_le_exp (x ^ 2 - 1)]

/-- x ≥ 0 で f(x)⁴ = x² e^{-x²}。 -/
theorem f_pow_four {x : ℝ} (hx : 0 ≤ x) : f x ^ 4 = x ^ 2 * exp (-x ^ 2) := by
  rw [f, mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt hx, ← exp_natCast_mul]
  push_cast
  ring_nf

/-- (1) 別解（不等式 eᵘ ≥ 1 + u）：f(x)（x ≥ 0）は最大値をとり，その値は M = e^{-1/4}。 -/
theorem part1 : IsGreatest (f '' Ici 0) (exp (-1 / 4)) := by
  refine ⟨⟨1, by norm_num, f_one⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx₀ : 0 ≤ x := hx
  have hf : 0 ≤ f x := by unfold f; positivity
  refine (pow_le_pow_iff_left₀ hf (exp_pos _).le (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
  rw [f_pow_four hx₀, ← exp_natCast_mul]
  have h := mul_le_mul_of_nonneg_right (sq_le_exp x) (exp_pos (-x ^ 2)).le
  rw [← exp_add] at h
  convert h using 2
  push_cast
  ring

end Alt.ExpIneq

namespace Alt.CompleteSquare

/-- V(t) = 5π(t - a/5)² + π(1 - e^{-25/2} - a²/5)（平方完成）。 -/
theorem V_eq_sq (t : ℝ) :
    V t = 5 * π * (t - a / 5) ^ 2 + π * (1 - exp (-25 / 2) - a ^ 2 / 5) := by
  rw [V_eq]
  ring

/-- (3) 別解（平方完成）：(2/3) f(5) ≤ t ≤ M（M = e^{-1/4} は (1) の答えを代入）の範囲で，V(t) の最小値は
π(1 - e^{-25/2} - a²/5)。 -/
theorem part3 :
    IsLeast (V '' Icc (2 / 3 * f 5) (exp (-1 / 4))) (π * (1 - exp (-25 / 2) - a ^ 2 / 5)) := by
  refine ⟨⟨a / 5, a_div_five_mem, by rw [V_eq_sq]; ring⟩, ?_⟩
  rintro _ ⟨t, -, rfl⟩
  rw [V_eq_sq]
  have := pi_pos
  nlinarith [sq_nonneg (t - a / 5)]

end Alt.CompleteSquare

end NyushiMath.Tsukuba.Y2025.General.Problem06
