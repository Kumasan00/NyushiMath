module

public import Mathlib
import NyushiMath.Lib.Trigonometric
import NyushiMath.Lib.Volume

/-!
# 一橋大学 2026年度入試 後期 文系 第5問 [II]

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem05II/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05II

open MeasureTheory Set Real Filter Topology

/-- f(x) = sin x / eˣ。 -/
noncomputable def f (x : ℝ) : ℝ := sin x / exp x

/-- (n - 1)π ≤ x ≤ nπ の範囲において y = f(x) と x 軸によって囲まれた部分：
(n - 1)π ≤ x ≤ nπ の範囲で，x 軸（y = 0）と y = f(x) の間にある点全体。 -/
def D (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (((n : ℝ) - 1) * π) (n * π) ∧ p.2 ∈ uIcc 0 (f p.1)}

/-- D を x 軸のまわりに1回転させてできる立体：D の点 (x, y) を x 軸のまわりに角 θ だけ
回転した点 (x, y cos θ, y sin θ) 全体。 -/
def solid (n : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D n, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 立体の体積 V_n。 -/
noncomputable def V (n : ℕ) : ℝ := (volume (solid n)).toReal

/-! ### 回転体の体積を積分で表す -/

/-- 立体の点 (x, y, z) は，(n - 1)π ≤ x ≤ nπ かつ y² + z² ≤ |f(x)|² となる点である
（x 軸からの距離が |f(x)| 以下）。 -/
theorem solid_eq (n : ℕ) :
    solid n = {q : ℝ × ℝ × ℝ | q.1 ∈ Icc (((n : ℝ) - 1) * π) (n * π) ∧
      (0 : ℝ) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ |f q.1| ^ 2} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp₁, hp₂⟩, θ, rfl⟩
    refine ⟨hp₁, by rw [zero_pow two_ne_zero]; positivity, ?_⟩
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
    rcases mem_uIcc.1 hp₂ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact sq_le_sq' (by linarith [abs_nonneg (f p.1)]) (h₂.trans (le_abs_self _))
    · exact sq_le_sq' ((neg_abs_le _).trans h₁) (h₂.trans (abs_nonneg _))
  · rintro ⟨hx, -, hs⟩
    obtain ⟨t, ht₀, ht₂⟩ : ∃ t : ℝ, 0 ≤ t ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = t ^ 2 :=
      ⟨_, sqrt_nonneg _, (sq_sqrt (by positivity)).symm⟩
    have ht₁ : t ≤ |f q.1| :=
      (pow_le_pow_iff_left₀ ht₀ (abs_nonneg _) two_ne_zero).1 (ht₂ ▸ hs)
    rcases le_total 0 (f q.1) with hf | hf
    · obtain ⟨θ, h₁, h₂⟩ := NyushiMath.exists_polar ht₂
      refine ⟨(q.1, t), ⟨hx, mem_uIcc.2 (Or.inl ⟨ht₀, ?_⟩)⟩, θ, by ext <;> simp [h₁, h₂]⟩
      rwa [abs_of_nonneg hf] at ht₁
    · obtain ⟨θ, h₁, h₂⟩ := NyushiMath.exists_polar (x := q.2.1) (y := q.2.2) (t := -t)
        (by rw [neg_sq]; exact ht₂)
      refine ⟨(q.1, -t), ⟨hx, mem_uIcc.2 (Or.inr ⟨?_, by linarith⟩)⟩, θ,
        by ext <;> simp [h₁, h₂]⟩
      rw [abs_of_nonpos hf] at ht₁
      linarith

/-- f(x)² = sin²x · e^{-2x}。 -/
theorem f_sq (x : ℝ) : f x ^ 2 = sin x ^ 2 * exp (-2 * x) := by
  rw [f, div_pow, div_eq_mul_inv, ← Real.exp_natCast_mul, ← exp_neg]
  congr 2
  push_cast
  ring

/-- 回転体の体積の公式より V_n = π∫_{(n-1)π}^{nπ} sin²x · e^{-2x} dx。 -/
theorem V_eq_integral (n : ℕ) :
    V n = π * ∫ x in ((n : ℝ) - 1) * π..n * π, sin x ^ 2 * exp (-2 * x) := by
  have hf : Continuous f := continuous_sin.div continuous_exp fun x ↦ (exp_pos x).ne'
  rw [V, solid_eq, NyushiMath.volume_solid_of_revolution (f := fun x ↦ |f x|) (g := fun _ ↦ 0)
    hf.abs continuous_const (by nlinarith [pi_pos]) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ abs_nonneg _)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [sq_abs, f_sq]
  ring

/-! ### 積分の計算 -/

/-- 端点 x = kπ（k は整数）では cos 2x = 1，sin 2x = 0。 -/
theorem cos_sin_two_mul_int_mul_pi (k : ℤ) :
    cos (2 * (k * π)) = 1 ∧ sin (2 * (k * π)) = 0 := by
  constructor
  · rw [show 2 * ((k : ℝ) * π) = k * (2 * π) by ring]
    exact cos_int_mul_two_pi k
  · rw [show 2 * ((k : ℝ) * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring]
    exact sin_int_mul_pi _

/-- A = ∫_a^b e^{-2x} dx = (e^{-2a} - e^{-2b})/2。 -/
theorem integral_exp_neg_two_mul (a b : ℝ) :
    ∫ x in a..b, exp (-2 * x) = (exp (-2 * a) - exp (-2 * b)) / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ exp x) (by norm_num : (-2 : ℝ) ≠ 0),
    integral_exp, smul_eq_mul]
  ring

/-- -(1/2)e^{-2x} は e^{-2x} の原始関数。 -/
theorem hasDerivAt_neg_exp_div_two (x : ℝ) :
    HasDerivAt (fun x ↦ -exp (-2 * x) / 2) (exp (-2 * x)) x := by
  have h₁ : HasDerivAt (fun x ↦ -2 * x) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2)
  convert h₁.exp.neg.div_const 2 using 1
  ring

/-- 部分積分：端点で cos 2x = 1 なら，J = ∫_a^b cos 2x · e^{-2x} dx について
J = [-(1/2)e^{-2x} cos 2x]_a^b - K = A - K（K = ∫_a^b sin 2x · e^{-2x} dx）。 -/
theorem integral_cos_mul_exp {a b : ℝ} (ha : cos (2 * a) = 1) (hb : cos (2 * b) = 1) :
    ∫ x in a..b, cos (2 * x) * exp (-2 * x) =
      (exp (-2 * a) - exp (-2 * b)) / 2 - ∫ x in a..b, sin (2 * x) * exp (-2 * x) := by
  have hu : ∀ x, HasDerivAt (fun x ↦ cos (2 * x)) (-sin (2 * x) * 2) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).const_mul 2).cos
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ ↦ hu x) (fun x _ ↦ hasDerivAt_neg_exp_div_two x)
    ((by fun_prop : Continuous fun x ↦ -sin (2 * x) * 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x ↦ exp (-2 * x)).intervalIntegrable _ _)
  have hK : ∫ x in a..b, -sin (2 * x) * 2 * (-exp (-2 * x) / 2) =
      ∫ x in a..b, sin (2 * x) * exp (-2 * x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [h, hK, ha, hb]
  ring

/-- 部分積分：端点で sin 2x = 0 なら，K = [-(1/2)e^{-2x} sin 2x]_a^b + J = J。 -/
theorem integral_sin_mul_exp {a b : ℝ} (ha : sin (2 * a) = 0) (hb : sin (2 * b) = 0) :
    ∫ x in a..b, sin (2 * x) * exp (-2 * x) = ∫ x in a..b, cos (2 * x) * exp (-2 * x) := by
  have hu : ∀ x, HasDerivAt (fun x ↦ sin (2 * x)) (cos (2 * x) * 2) x := fun x ↦ by
    simpa using ((hasDerivAt_id x).const_mul 2).sin
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (fun x _ ↦ hu x) (fun x _ ↦ hasDerivAt_neg_exp_div_two x)
    ((by fun_prop : Continuous fun x ↦ cos (2 * x) * 2).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x ↦ exp (-2 * x)).intervalIntegrable _ _)
  have hJ : ∫ x in a..b, cos (2 * x) * 2 * (-exp (-2 * x) / 2) =
      -∫ x in a..b, cos (2 * x) * exp (-2 * x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [h, hJ, ha, hb]
  ring

/-- J = A - K，K = J より J = A/2 = (e^{-2a} - e^{-2b})/4。 -/
theorem integral_cos_mul_exp_eq {a b : ℝ} (hca : cos (2 * a) = 1) (hcb : cos (2 * b) = 1)
    (hsa : sin (2 * a) = 0) (hsb : sin (2 * b) = 0) :
    ∫ x in a..b, cos (2 * x) * exp (-2 * x) = (exp (-2 * a) - exp (-2 * b)) / 4 := by
  have h₁ := integral_cos_mul_exp hca hcb
  have h₂ := integral_sin_mul_exp hsa hsb
  linarith

/-- 半角公式 sin²x = (1 - cos 2x)/2 より ∫_a^b sin²x · e^{-2x} dx = (A - J)/2 = A/4。 -/
theorem integral_sin_sq_mul_exp {a b : ℝ} (hca : cos (2 * a) = 1) (hcb : cos (2 * b) = 1)
    (hsa : sin (2 * a) = 0) (hsb : sin (2 * b) = 0) :
    ∫ x in a..b, sin x ^ 2 * exp (-2 * x) = (exp (-2 * a) - exp (-2 * b)) / 8 := by
  have hA := integral_exp_neg_two_mul a b
  have hJ := integral_cos_mul_exp_eq hca hcb hsa hsb
  have hc₁ : Continuous fun x ↦ exp (-2 * x) := by fun_prop
  have hc₂ : Continuous fun x ↦ cos (2 * x) * exp (-2 * x) := by fun_prop
  calc ∫ x in a..b, sin x ^ 2 * exp (-2 * x)
      = ∫ x in a..b, (1 / 2 * exp (-2 * x) - 1 / 2 * (cos (2 * x) * exp (-2 * x))) :=
        intervalIntegral.integral_congr fun x _ ↦ by rw [sin_sq_eq_half_sub]; ring
    _ = 1 / 2 * (∫ x in a..b, exp (-2 * x)) -
          1 / 2 * ∫ x in a..b, cos (2 * x) * exp (-2 * x) := by
        rw [intervalIntegral.integral_sub ((hc₁.intervalIntegrable _ _).const_mul _)
            ((hc₂.intervalIntegrable _ _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = (exp (-2 * a) - exp (-2 * b)) / 8 := by
        rw [hA, hJ]
        ring

/-- ∫_{(n-1)π}^{nπ} sin²x · e^{-2x} dx = (e^{-2(n-1)π} - e^{-2nπ})/8
（a = (n - 1)π，b = nπ では cos 2a = cos 2b = 1，sin 2a = sin 2b = 0）。 -/
theorem integral_eq (n : ℕ) :
    ∫ x in ((n : ℝ) - 1) * π..n * π, sin x ^ 2 * exp (-2 * x) =
      (exp (-2 * ((n : ℝ) - 1) * π) - exp (-2 * n * π)) / 8 := by
  obtain ⟨hca, hsa⟩ := cos_sin_two_mul_int_mul_pi ((n : ℤ) - 1)
  obtain ⟨hcb, hsb⟩ := cos_sin_two_mul_int_mul_pi n
  push_cast at hca hsa hcb hsb
  rw [integral_sin_sq_mul_exp hca hcb hsa hsb]
  ring_nf

/-- (1) 正の整数 n に対し，V_n = (π/8)(e^{-2(n-1)π} - e^{-2nπ})。 -/
theorem part1 (n : ℕ) (_hn : 1 ≤ n) :
    V n = π / 8 * (exp (-2 * ((n : ℝ) - 1) * π) - exp (-2 * n * π)) := by
  rw [V_eq_integral n, integral_eq]
  ring

/-! ### 無限級数 -/

/-- 部分和は ∑_{n=1}^N V_n = (π/8)(1 - e^{-2Nπ})（隣り合う項が打ち消し合う）。 -/
theorem sum_V (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, V n = π / 8 * (1 - exp (-2 * N * π)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, part1 (N + 1) (by omega)]
    push_cast
    ring_nf

/-- (2) 無限級数 ∑_{n=1}^∞ V_n の和は π/8。 -/
theorem part2 :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, V n) atTop (𝓝 (π / 8)) := by
  have h : Tendsto (fun N : ℕ ↦ exp (-2 * N * π)) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    have : Tendsto (fun N : ℕ ↦ (N : ℝ) * (2 * π)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    convert tendsto_neg_atTop_atBot.comp this using 2 with N
    simp only [Function.comp_apply]
    ring
  simp_rw [sum_V]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (π / 8)


namespace Alt.Antiderivative

/-- G(x) = -e^{-2x}(3 sin²x + 2 sin x cos x + cos²x)/8 は sin²x · e^{-2x} の原始関数。 -/
theorem hasDerivAt_antideriv (x : ℝ) :
    HasDerivAt (fun x ↦ -exp (-2 * x) * (3 * sin x ^ 2 + 2 * sin x * cos x + cos x ^ 2) / 8)
      (sin x ^ 2 * exp (-2 * x)) x := by
  have h₁ : HasDerivAt (fun x ↦ -2 * x) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2)
  have hs₂ := (hasDerivAt_sin x).pow 2
  have hc₂ := (hasDerivAt_cos x).pow 2
  have hsc := ((hasDerivAt_sin x).const_mul 2).mul (hasDerivAt_cos x)
  have h := ((h₁.exp).neg.mul (((hs₂.const_mul 3).add hsc).add hc₂)).div_const 8
  convert h using 1
  norm_num
  ring

/-- sin x = 0 となる x（x = kπ）では cos²x = 1 より G(x) = -e^{-2x}/8。 -/
theorem antideriv_at {x : ℝ} (hs : sin x = 0) :
    -exp (-2 * x) * (3 * sin x ^ 2 + 2 * sin x * cos x + cos x ^ 2) / 8 = -exp (-2 * x) / 8 := by
  have hc : cos x ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq x]
  rw [hs, hc]
  ring

/-- ∫_{(n-1)π}^{nπ} sin²x · e^{-2x} dx = (e^{-2(n-1)π} - e^{-2nπ})/8。 -/
theorem integral_eq (n : ℕ) :
    ∫ x in ((n : ℝ) - 1) * π..n * π, sin x ^ 2 * exp (-2 * x) =
      (exp (-2 * ((n : ℝ) - 1) * π) - exp (-2 * n * π)) / 8 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_antideriv x)
    ((by fun_prop : Continuous fun x ↦ sin x ^ 2 * exp (-2 * x)).intervalIntegrable _ _)]
  have h₁ : sin (n * π) = 0 := sin_nat_mul_pi n
  have h₂ : sin (((n : ℝ) - 1) * π) = 0 := by
    rw [sub_one_mul, sin_sub_pi, h₁, neg_zero]
  rw [antideriv_at h₁, antideriv_at h₂]
  ring_nf

/-- (1) 別解（原始関数）：正の整数 n に対し，V_n = (π/8)(e^{-2(n-1)π} - e^{-2nπ})。 -/
theorem part1 (n : ℕ) (_hn : 1 ≤ n) :
    V n = π / 8 * (exp (-2 * ((n : ℝ) - 1) * π) - exp (-2 * n * π)) := by
  rw [V_eq_integral n, integral_eq]
  ring

end Alt.Antiderivative

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05II
