module

public import Mathlib
import NyushiMath.Lib.Area

/-!
# 慶應義塾大学 2026年度入試 薬学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Pharmacy/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Pharmacy.Problem03

open MeasureTheory Set Real

/-- 関数 f(x) = e⁻ˣ（定義域は x ≧ 0）。 -/
noncomputable def f (x : ℝ) : ℝ := exp (-x)

/-- 関数 g(x) = e⁻ˣ cos 2x（定義域は x ≧ 0）。 -/
noncomputable def g (x : ℝ) : ℝ := exp (-x) * cos (2 * x)

/-- a_k は，y = f(x) と y = g(x)（x ≧ 0）の共有点を x 座標が小さい順に P₀，P₁，… と表したときの
P_k の x 座標：a₀ < a₁ < … で，その全体が共有点の x 座標（x ≧ 0 で f(x) = g(x) となる x）の全体に
一致する。a₀ = 0 である。 -/
def IsA (a : ℕ → ℝ) : Prop :=
  StrictMono a ∧ range a = {x | 0 ≤ x ∧ f x = g x} ∧ a 0 = 0

/-- 共有点の x 座標は nπ（n は整数）：e⁻ˣ > 0 なので，f(x) = g(x) ⇔ cos 2x = 1 ⇔ x = nπ。 -/
theorem f_eq_g_iff (x : ℝ) : f x = g x ↔ ∃ n : ℤ, x = n * π := by
  rw [f, g, eq_comm, mul_eq_left₀ (exp_pos _).ne', cos_eq_one_iff]
  exact exists_congr fun n ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- x ≧ 0 での共有点の x 座標の全体は {kπ | k = 0，1，2，…}。 -/
theorem range_mul_pi : range (fun k : ℕ ↦ k * π) = {x | 0 ≤ x ∧ f x = g x} := by
  ext x
  simp only [mem_range, mem_ofPred_eq, f_eq_g_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨by positivity, k, by simp⟩
  · rintro ⟨hx, n, rfl⟩
    have hn : 0 ≤ n := by exact_mod_cast nonneg_of_mul_nonneg_left hx pi_pos
    lift n to ℕ using hn
    exact ⟨n, by simp⟩

/-- 数列 kπ（k = 0，1，2，…）は狭義単調増加。 -/
theorem strictMono_mul_pi : StrictMono fun k : ℕ ↦ k * π :=
  Nat.strictMono_cast.mul_const pi_pos

/-- 共有点の x 座標を小さい順に並べた列 a_k が存在する。 -/
theorem exists_isA : ∃ a, IsA a :=
  ⟨fun k ↦ k * π, strictMono_mul_pi, range_mul_pi, by simp⟩

/-- 区間 [a_k, a_{k+1}] において，2 つの曲線 y = f(x) と y = g(x) に囲まれる図形：
a_k ≦ x ≦ a_{k+1} の範囲で，y = f(x) と y = g(x) の間にある点全体（境界を含む）。 -/
def region (a : ℕ → ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (a k) (a (k + 1)) ∧ p.2 ∈ uIcc (f p.1) (g p.1)}

/-- 図形の面積 A_k。 -/
noncomputable def A (a : ℕ → ℝ) (k : ℕ) : ℝ := (volume (region a k)).toReal

/-! ### 主定理 -/

/-- (1) (タ) (e⁻ˣ sin 2x)' = e⁻ˣ(2 cos 2x - sin 2x)，(チ) (e⁻ˣ cos 2x)' = -e⁻ˣ(cos 2x + 2 sin 2x)。 -/
theorem part1 (x : ℝ) :
    HasDerivAt (fun x ↦ exp (-x) * sin (2 * x))
        (exp (-x) * (2 * cos (2 * x) - sin (2 * x))) x ∧
      HasDerivAt (fun x ↦ exp (-x) * cos (2 * x))
        (-exp (-x) * (cos (2 * x) + 2 * sin (2 * x))) x := by
  have he : HasDerivAt (fun x ↦ exp (-x)) (exp (-x) * -1) x := (hasDerivAt_neg x).exp
  have hl : HasDerivAt (fun x ↦ 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  exact ⟨(he.fun_mul hl.sin).congr_deriv (by ring), (he.fun_mul hl.cos).congr_deriv (by ring)⟩

/-- (1) の結果の (第1式) × 2 - (第2式) を 5 で割ると，
{(e⁻ˣ/5)(2 sin 2x - cos 2x)}' = e⁻ˣ cos 2x。 -/
theorem hasDerivAt_antideriv (x : ℝ) :
    HasDerivAt (fun x ↦ exp (-x) / 5 * (2 * sin (2 * x) - cos (2 * x)))
      (exp (-x) * cos (2 * x)) x := by
  obtain ⟨hs, hc⟩ := part1 x
  refine (((hs.const_mul 2).fun_sub hc).div_const 5).congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_) |>.congr_deriv ?_ <;> ring

/-- x ≧ 0 での不定積分：G' = h のとき，x ≧ 0 で F' = h となる F は G + C（C は定数）に限る。 -/
theorem hasDerivWithinAt_iff_exists_eq_add {F G h : ℝ → ℝ} (hG : ∀ x, HasDerivAt G (h x) x) :
    (∀ x ∈ Ici 0, HasDerivWithinAt F (h x) (Ici 0) x) ↔ ∃ C, ∀ x ∈ Ici 0, F x = G x + C := by
  constructor
  · intro hF
    refine ⟨F 0 - G 0, fun x (hx : 0 ≤ x) ↦ ?_⟩
    have hd (y : ℝ) (hy : 0 ≤ y) : HasDerivWithinAt (fun x ↦ F x - G x) 0 (Ici 0) y :=
      ((hF y hy).fun_sub (hG y).hasDerivWithinAt).congr_deriv (sub_self _)
    have := constant_of_has_deriv_right_zero (f := fun x ↦ F x - G x) (a := 0) (b := x)
      (fun y hy ↦ (hd y hy.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun y hy ↦ (hd y hy.1).mono (Ici_subset_Ici.2 hy.1)) x ⟨hx, le_rfl⟩
    linarith
  · rintro ⟨C, hC⟩ x hx
    exact ((hG x).add_const C).hasDerivWithinAt.congr hC (hC x hx)

/-- (2) (ツ) ∫ e⁻ˣ cos 2x dx = (e⁻ˣ/5)(2 sin 2x - cos 2x) + C（C は積分定数）：x ≧ 0 で
F' = e⁻ˣ cos 2x となる（端点 x = 0 では右側微分係数で考える）F は，この形の関数に限る。 -/
theorem part2 (F : ℝ → ℝ) :
    (∀ x ∈ Ici 0, HasDerivWithinAt F (exp (-x) * cos (2 * x)) (Ici 0) x) ↔
      ∃ C, ∀ x ∈ Ici 0, F x = exp (-x) / 5 * (2 * sin (2 * x) - cos (2 * x)) + C :=
  hasDerivWithinAt_iff_exists_eq_add hasDerivAt_antideriv

/-- (3) (i) (テ) a_k = kπ。 -/
theorem part3_1 {a : ℕ → ℝ} (ha : IsA a) (k : ℕ) : a k = k * π :=
  congrFun ((ha.1.range_inj_of_wellFoundedLT strictMono_mul_pi).1
    (ha.2.1.trans range_mul_pi.symm)) k

/-- つねに g(x) ≦ f(x)（cos 2x ≦ 1 と e⁻ˣ > 0 から）。 -/
theorem g_le_f (x : ℝ) : g x ≤ f x :=
  mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)

/-- つねに f ≧ g なので，A_k = ∫_{kπ}^{(k+1)π} (f(x) - g(x)) dx。 -/
theorem A_eq_integral {a : ℕ → ℝ} (ha : IsA a) (k : ℕ) :
    A a k = ∫ x in k * π..(k + 1 : ℕ) * π, (f x - g x) := by
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  rw [A, region, NyushiMath.area_between_uIcc (ha.1.monotone k.le_succ) hf.continuousOn
    hg.continuousOn, part3_1 ha, part3_1 ha]
  exact intervalIntegral.integral_congr fun x _ ↦ abs_of_nonneg (sub_nonneg.2 (g_le_f x))

/-- (2) の結果から，∫_a^b (f(x) - g(x)) dx = [-e⁻ˣ - (e⁻ˣ/5)(2 sin 2x - cos 2x)]_a^b。 -/
theorem integral_f_sub_g (a b : ℝ) :
    ∫ x in a..b, (f x - g x) =
      (-exp (-b) - exp (-b) / 5 * (2 * sin (2 * b) - cos (2 * b))) -
        (-exp (-a) - exp (-a) / 5 * (2 * sin (2 * a) - cos (2 * a))) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ -exp (-x) - exp (-x) / 5 * (2 * sin (2 * x) - cos (2 * x))) (fun x _ ↦ ?_)
    (by unfold f g; exact Continuous.intervalIntegrable (by fun_prop) _ _)
  exact ((hasDerivAt_neg x).exp.fun_neg.fun_sub (hasDerivAt_antideriv x)).congr_deriv
    (by unfold f g; ring)

/-- (ト) A₀ = ∫_0^π (f(x) - g(x)) dx = (4/5)(1 - e^{-π})。 -/
theorem A_zero {a : ℕ → ℝ} (ha : IsA a) : A a 0 = 4 / 5 * (1 - exp (-π)) := by
  rw [A_eq_integral ha, integral_f_sub_g]
  simp
  ring

/-- x を kπ だけ増やすと，f - g の値は e^{-kπ} 倍になる（cos 2x は周期 π）。 -/
theorem f_sub_g_add (k : ℕ) (x : ℝ) :
    f (x + k * π) - g (x + k * π) = exp (-(k * π)) * (f x - g x) := by
  rw [f, g, f, g, show 2 * (x + k * π) = 2 * x + k * (2 * π) by ring, cos_add_nat_mul_two_pi,
    neg_add, exp_add]
  ring

/-- (ナ) x = t + kπ と置換して，A_k = ∫_0^π e^{-kπ}(f(t) - g(t)) dt = e^{-kπ} A₀。 -/
theorem A_eq_mul_A_zero {a : ℕ → ℝ} (ha : IsA a) (k : ℕ) :
    A a k = exp (-(k * π)) * A a 0 := by
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := π)
    (fun x ↦ f x - g x) (k * π)
  rw [zero_add, show π + k * π = (k + 1 : ℕ) * π by push_cast; ring] at h
  rw [A_eq_integral ha k, A_eq_integral ha 0, ← h]
  simp only [f_sub_g_add, intervalIntegral.integral_const_mul]
  simp

/-- (3) (ii) (ト) A₀ = (4/5)(1 - e^{-π})，(ナ) A_k = e^{-kπ} A₀。 -/
theorem part3_2 {a : ℕ → ℝ} (ha : IsA a) :
    A a 0 = 4 / 5 * (1 - exp (-π)) ∧ ∀ k : ℕ, A a k = exp (-(k * π)) * A a 0 :=
  ⟨A_zero ha, A_eq_mul_A_zero ha⟩

/-- (3) (iii) (ニ) 無限級数 A₀ + A₁ + A₂ + … の和は 4/5。 -/
theorem part3_3 {a : ℕ → ℝ} (ha : IsA a) : HasSum (A a) (4 / 5) := by
  -- 初項 A₀，公比 e^{-π}（0 < e^{-π} < 1）の無限等比級数
  obtain ⟨h₀, hk⟩ := part3_2 ha
  have hr : exp (-π) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos pi_pos)
  have hr' : 1 - exp (-π) ≠ 0 := (sub_pos.2 hr).ne'
  have h := (hasSum_geometric_of_lt_one (exp_pos _).le hr).mul_left (A a 0)
  rw [h₀, mul_assoc, mul_inv_cancel₀ hr', mul_one] at h
  refine h.congr_fun fun k ↦ ?_
  rw [hk, h₀, ← exp_natCast_mul, mul_neg, mul_comm]

/-! ### 別解 -/

namespace Alt.IntegrationByParts

/-- 1回目の部分積分：∫_0^x e⁻ᵗ cos 2t dt = 1 - e⁻ˣ cos 2x - 2∫_0^x e⁻ᵗ sin 2t dt。 -/
theorem integral_cos (x : ℝ) : ∫ t in 0..x, exp (-t) * cos (2 * t) =
    1 - exp (-x) * cos (2 * x) - 2 * ∫ t in 0..x, exp (-t) * sin (2 * t) := by
  have h := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := x)
    (u := fun t ↦ -exp (-t)) (u' := fun t ↦ exp (-t)) (v := fun t ↦ cos (2 * t))
    (v' := fun t ↦ -sin (2 * t) * 2)
    (fun t _ ↦ (hasDerivAt_neg t).exp.fun_neg.congr_deriv (by ring))
    (fun t _ ↦ (((hasDerivAt_id t).const_mul 2).cos).congr_deriv (by simp))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  have h' : ∫ t in 0..x, -exp (-t) * (-sin (2 * t) * 2) =
      2 * ∫ t in 0..x, exp (-t) * sin (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h'] at h
  simp only [mul_zero, neg_zero, exp_zero, cos_zero] at h
  linarith

/-- 2回目の部分積分：∫_0^x e⁻ᵗ sin 2t dt = -e⁻ˣ sin 2x + 2∫_0^x e⁻ᵗ cos 2t dt。 -/
theorem integral_sin (x : ℝ) : ∫ t in 0..x, exp (-t) * sin (2 * t) =
    -(exp (-x) * sin (2 * x)) + 2 * ∫ t in 0..x, exp (-t) * cos (2 * t) := by
  have h := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := x)
    (u := fun t ↦ -exp (-t)) (u' := fun t ↦ exp (-t)) (v := fun t ↦ sin (2 * t))
    (v' := fun t ↦ cos (2 * t) * 2)
    (fun t _ ↦ (hasDerivAt_neg t).exp.fun_neg.congr_deriv (by ring))
    (fun t _ ↦ (((hasDerivAt_id t).const_mul 2).sin).congr_deriv (by simp))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  have h' : ∫ t in 0..x, -exp (-t) * (cos (2 * t) * 2) =
      -(2 * ∫ t in 0..x, exp (-t) * cos (2 * t)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [h'] at h
  simp only [mul_zero, sin_zero] at h
  linarith

/-- 2回の部分積分で元の積分が現れるので，それについて解いて
∫_0^x e⁻ᵗ cos 2t dt = (e⁻ˣ/5)(2 sin 2x - cos 2x) + 1/5。 -/
theorem integral_eq (x : ℝ) : ∫ t in 0..x, exp (-t) * cos (2 * t) =
    exp (-x) / 5 * (2 * sin (2 * x) - cos (2 * x)) + 1 / 5 := by
  linarith [integral_cos x, integral_sin x]

/-- (2) 別解（部分積分を2回行う）：(ツ) ∫ e⁻ˣ cos 2x dx = (e⁻ˣ/5)(2 sin 2x - cos 2x) + C。 -/
theorem part2 (F : ℝ → ℝ) :
    (∀ x ∈ Ici 0, HasDerivWithinAt F (exp (-x) * cos (2 * x)) (Ici 0) x) ↔
      ∃ C, ∀ x ∈ Ici 0, F x = exp (-x) / 5 * (2 * sin (2 * x) - cos (2 * x)) + C := by
  have hc : Continuous fun t ↦ exp (-t) * cos (2 * t) := by fun_prop
  rw [hasDerivWithinAt_iff_exists_eq_add fun x ↦ (hc.integral_hasStrictDerivAt 0 x).hasDerivAt]
  simp only [integral_eq, add_assoc]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨1 / 5 + C, hC⟩, fun ⟨C, hC⟩ ↦ ⟨C - 1 / 5, by simpa using hC⟩⟩

end Alt.IntegrationByParts

namespace Alt.ComplexExp

open Complex in
/-- e^{(-1+2i)x} = e⁻ˣ(cos 2x + i sin 2x)（オイラーの公式）。 -/
theorem cexp_eq (x : ℝ) : cexp ((-1 + 2 * I) * x) =
    (Real.exp (-x) : ℂ) * (Real.cos (2 * x) + Real.sin (2 * x) * I) := by
  rw [show (-1 + 2 * I) * x = (-x : ℝ) + (2 * x : ℝ) * I by push_cast; ring, Complex.exp_add,
    exp_mul_I]
  push_cast
  rfl

open Complex in
/-- e^{(-1+2i)x} の原始関数 e^{(-1+2i)x}/(-1+2i) = e^{(-1+2i)x}(-1-2i)/5 の実部をとると，
{(e⁻ˣ/5)(2 sin 2x - cos 2x)}' = e⁻ˣ cos 2x。 -/
theorem hasDerivAt_antideriv (x : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-x) / 5 * (2 * Real.sin (2 * x) - Real.cos (2 * x)))
      (Real.exp (-x) * Real.cos (2 * x)) x := by
  have hd : HasDerivAt (fun z : ℂ ↦ cexp ((-1 + 2 * I) * z) * ((-1 - 2 * I) / 5))
      (cexp ((-1 + 2 * I) * x)) x := by
    refine ((((hasDerivAt_id (x : ℂ)).const_mul (-1 + 2 * I)).cexp).mul_const _).congr_deriv ?_
    have h : (-1 + 2 * I) * ((-1 - 2 * I) / 5) = 1 := by linear_combination -4 / 5 * I_sq
    simp only [id, mul_one]
    rw [mul_assoc, h, mul_one]
  have h := hd.real_of_complex
  simp only [cexp_eq] at h
  refine (h.congr_of_eventuallyEq (.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [mul_assoc, re_ofReal_mul,
      show ((Real.cos (2 * y) : ℂ) + Real.sin (2 * y) * I) * ((-1 - 2 * I) / 5) =
        ((2 * Real.sin (2 * y) - Real.cos (2 * y)) / 5 : ℝ) +
          ((-2 * Real.cos (2 * y) - Real.sin (2 * y)) / 5 : ℝ) * I by
        push_cast; linear_combination -2 / 5 * Complex.sin (2 * y) * I_sq,
      add_re, ofReal_re, re_ofReal_mul, I_re]
    ring
  · rw [re_ofReal_mul, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- (2) 別解（複素指数関数の実部）：(ツ) ∫ e⁻ˣ cos 2x dx = (e⁻ˣ/5)(2 sin 2x - cos 2x) + C。 -/
theorem part2 (F : ℝ → ℝ) :
    (∀ x ∈ Ici 0, HasDerivWithinAt F (exp (-x) * cos (2 * x)) (Ici 0) x) ↔
      ∃ C, ∀ x ∈ Ici 0, F x = exp (-x) / 5 * (2 * sin (2 * x) - cos (2 * x)) + C :=
  hasDerivWithinAt_iff_exists_eq_add hasDerivAt_antideriv

end Alt.ComplexExp

namespace Alt.WholeInterval

/-- 0 から nπ までの面積の和をまとめて積分する：
A₀ + A₁ + … + A_{n-1} = ∫_0^{nπ} (f(x) - g(x)) dx = (4/5)(1 - e^{-nπ})。 -/
theorem sum_A {a : ℕ → ℝ} (ha : IsA a) (n : ℕ) :
    ∑ k ∈ Finset.range n, A a k = 4 / 5 * (1 - exp (-(n * π))) := by
  have hc : Continuous fun x ↦ f x - g x := by unfold f g; fun_prop
  simp only [A_eq_integral ha]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ k * π)
    fun k _ ↦ hc.intervalIntegrable _ _, integral_f_sub_g,
    show 2 * (n * π) = (2 * n : ℕ) * π by push_cast; ring, sin_nat_mul_pi, cos_nat_mul_pi]
  simp
  ring

/-- (3) (iii) 別解（0 から nπ までまとめて積分する）：(ニ) 無限級数 A₀ + A₁ + A₂ + … の和は 4/5。 -/
theorem part3_3 {a : ℕ → ℝ} (ha : IsA a) : HasSum (A a) (4 / 5) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ by unfold A; positivity]
  simp only [sum_A ha]
  have h : Filter.Tendsto (fun n : ℕ ↦ exp (-(n * π))) .atTop (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos)
  simpa using (h.const_sub 1).const_mul (4 / 5)

end Alt.WholeInterval

end NyushiMath.Keio.Y2026.Pharmacy.Problem03
