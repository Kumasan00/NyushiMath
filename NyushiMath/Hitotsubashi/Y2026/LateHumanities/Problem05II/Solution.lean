module

public import Mathlib
import NyushiMath.Lib.Integral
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
      (0 : ℝ) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 ≤ |f q.1| ^ 2} :=
  NyushiMath.solid_of_revolution_uIcc_zero_eq f _ _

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
    hf.abs.continuousOn continuousOn_const (by nlinarith [pi_pos]) (fun _ _ ↦ le_rfl)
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

/-- 端点で cos 2x = 1，sin 2x = 0 なら，J = ∫_a^b cos 2x · e^{-2x} dx について
J = [e^{-2x}(-2 cos 2x + 2 sin 2x)/8]_a^b = (e^{-2a} - e^{-2b})/4 = A/2。 -/
theorem integral_cos_mul_exp_eq {a b : ℝ} (hca : cos (2 * a) = 1) (hcb : cos (2 * b) = 1)
    (hsa : sin (2 * a) = 0) (hsb : sin (2 * b) = 0) :
    ∫ x in a..b, cos (2 * x) * exp (-2 * x) = (exp (-2 * a) - exp (-2 * b)) / 4 := by
  simp_rw [mul_comm (cos _)]
  rw [NyushiMath.integral_exp_mul_cos (by norm_num), hca, hcb, hsa, hsb]
  ring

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

namespace Alt.SelfSimilar

/-- f(x + π) = -e^{-π} f(x)（グラフを π だけ平行移動すると，高さが e^{-π} 倍になり上下が反転する）。 -/
theorem f_add_pi (x : ℝ) : f (x + π) = -exp (-π) * f x := by
  rw [f, f, sin_add_pi, exp_add, exp_neg]
  have h₁ := (exp_pos x).ne'
  have h₂ := (exp_pos π).ne'
  field_simp

/-- 回転体の体積の公式より V_n = π∫_{(n-1)π}^{nπ} f(x)² dx。 -/
theorem V_eq_integral_sq (n : ℕ) : V n = π * ∫ x in ((n : ℝ) - 1) * π..n * π, f x ^ 2 := by
  simp_rw [V_eq_integral, f_sq]

/-- x を π ずらす置換により V_{n+1} = e^{-2π} V_n。 -/
theorem V_succ (n : ℕ) : V (n + 1) = exp (-2 * π) * V n := by
  have he : (-exp (-π)) ^ 2 = exp (-2 * π) := by
    rw [neg_sq, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h : ∫ x in ((n : ℝ) - 1) * π..n * π, f (x + π) ^ 2 =
      ∫ x in (((n + 1 : ℕ) : ℝ) - 1) * π..(n + 1 : ℕ) * π, f x ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun x ↦ f x ^ 2)]
    congr 1 <;> push_cast <;> ring
  rw [V_eq_integral_sq, V_eq_integral_sq, ← h]
  simp_rw [f_add_pi, mul_pow, he, intervalIntegral.integral_const_mul]
  ring

/-- V_1 = π∫_0^π sin²x · e^{-2x} dx = (π/8)(1 - e^{-2π})。 -/
theorem V_one : V 1 = π / 8 * (1 - exp (-2 * π)) := by
  rw [V_eq_integral, show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num, Nat.cast_one, zero_mul, one_mul,
    integral_sin_sq_mul_exp (by simp) cos_two_pi (by simp) sin_two_pi, mul_zero, exp_zero]
  ring

/-- 数列 V_1，V_2，… は初項 V_1，公比 e^{-2π} の等比数列：V_{n+1} = V_1 (e^{-2π})ⁿ。 -/
theorem V_succ_eq (n : ℕ) : V (n + 1) = V 1 * exp (-2 * π) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [V_succ, ih]
    ring

/-- (1) 別解（平行移動と等比級数）：正の整数 n に対し，V_n = (π/8)(e^{-2(n-1)π} - e^{-2nπ})。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    V n = π / 8 * (exp (-2 * ((n : ℝ) - 1) * π) - exp (-2 * n * π)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h₁ : exp (-2 * (((k + 1 : ℕ) : ℝ) - 1) * π) = exp (-2 * π) ^ k := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h₂ : exp (-2 * ((k + 1 : ℕ) : ℝ) * π) = exp (-2 * π) ^ (k + 1) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [V_succ_eq, V_one, h₁, h₂]
  ring

/-- (2) 別解（平行移動と等比級数）：無限級数 ∑_{n=1}^∞ V_n の和は V_1/(1 - e^{-2π}) = π/8。 -/
theorem part2 :
    Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, V n) atTop (𝓝 (π / 8)) := by
  -- 公比は 0 < e^{-2π} < 1
  have hr : exp (-2 * π) < 1 := exp_lt_one_iff.2 (by linarith [pi_pos])
  have hs := ((hasSum_geometric_of_lt_one (exp_pos _).le hr).mul_left (V 1)).tendsto_sum_nat
  have hne : 1 - exp (-2 * π) ≠ 0 := (sub_pos.2 hr).ne'
  rw [V_one, mul_assoc, mul_inv_cancel₀ hne, mul_one, ← V_one] at hs
  refine hs.congr fun N ↦ ?_
  rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.sum_Ico_add' V 0 N 1]
  exact Finset.sum_congr rfl fun n _ ↦ (V_succ_eq n).symm

end Alt.SelfSimilar

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05II
