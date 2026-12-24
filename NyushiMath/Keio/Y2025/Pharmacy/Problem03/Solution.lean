module

public import Mathlib
import NyushiMath.Lib.Integral
import NyushiMath.Lib.InverseFunction

/-!
# 慶應義塾大学 2025年度入試 薬学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Pharmacy/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Pharmacy.Problem03

/-- 関数 f(x) = x/3 + √(x²/9 + 8)（定義域は x ≧ 0）。 -/
noncomputable def f (x : ℝ) : ℝ := 1 / 3 * x + √(1 / 9 * x ^ 2 + 8)

/-- g(x) の定義域：f の値域 {f(x) | x ≧ 0}。 -/
noncomputable def domain : Set ℝ := f '' Set.Ici 0

/-- y = g(x) は y = f(x) (x ≧ 0) の逆関数：g は f の値域を x ≧ 0 に写し，f と互いに逆。 -/
def IsInverse (g : ℝ → ℝ) : Prop :=
  Set.MapsTo g domain (Set.Ici 0) ∧ Set.InvOn g f (Set.Ici 0) domain

/-- f は x ≧ 0 で狭義単調増加。 -/
theorem strictMonoOn_f : StrictMonoOn f (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx : 0 ≤ x := hx
  have h : √(1 / 9 * x ^ 2 + 8) ≤ √(1 / 9 * y ^ 2 + 8) := Real.sqrt_le_sqrt (by gcongr)
  unfold f
  linarith

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- f(0) = 2√2。 -/
theorem f_zero : f 0 = 2 * √2 := by
  rw [f, show (1 / 9 * 0 ^ 2 + 8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  ring

/-- f(3) = 4。 -/
theorem f_three : f 3 = 4 := by
  rw [f, show (1 / 9 * 3 ^ 2 + 8 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- y = f(x) (x ≧ 0) の逆関数 g が存在する。 -/
theorem exists_isInverse : ∃ g, IsInverse g :=
  NyushiMath.exists_inverse strictMonoOn_f.injOn

/-- x ≧ 0 のとき f(x) ≧ 2√2（f は単調増加で f(0) = 2√2）。 -/
theorem le_f {x : ℝ} (hx : 0 ≤ x) : 2 * √2 ≤ f x :=
  f_zero ▸ strictMonoOn_f.monotoneOn Set.self_mem_Ici hx hx

/-- y = f(x) (x ≧ 0) を x について解くと x = 3(y² - 8)/(2y)：y - x/3 = √(x²/9 + 8) の両辺を2乗すると
2xy/3 = y² - 8。 -/
theorem eq_of_f_eq {x y : ℝ} (hx : 0 ≤ x) (h : f x = y) : x = 3 * (y ^ 2 - 8) / (2 * y) := by
  have hy : 0 < y := h ▸ (by positivity : (0 : ℝ) < 2 * √2).trans_le (le_f hx)
  have hs : √(1 / 9 * x ^ 2 + 8) = y - 1 / 3 * x := by rw [← h, f]; ring
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 / 9 * x ^ 2 + 8)
  rw [hs] at hsq
  rw [eq_div_iff (by positivity)]
  linarith

/-- 逆に y ≧ 2√2 のとき，x = 3(y² - 8)/(2y) は x ≧ 0 と f(x) = y を満たす。 -/
theorem f_inverse_formula {y : ℝ} (hy : 2 * √2 ≤ y) :
    0 ≤ 3 * (y ^ 2 - 8) / (2 * y) ∧ f (3 * (y ^ 2 - 8) / (2 * y)) = y := by
  have hy0 : 0 < y := (by positivity : (0 : ℝ) < 2 * √2).trans_le hy
  have hy8 : 8 ≤ y ^ 2 := by
    calc (8 : ℝ) = (2 * √2) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      _ ≤ y ^ 2 := by gcongr
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  have hs : 1 / 9 * (3 * (y ^ 2 - 8) / (2 * y)) ^ 2 + 8 = ((y ^ 2 + 8) / (2 * y)) ^ 2 := by
    field_simp
    ring
  rw [f, hs, Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- f(x) (x ≧ 0) の値域は y ≧ 2√2。 -/
theorem domain_eq : domain = Set.Ici (2 * √2) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact le_f hx
  · intro hy
    exact ⟨_, (f_inverse_formula hy).1, (f_inverse_formula hy).2⟩

/-- 2√2 < 4。 -/
theorem two_mul_sqrt_two_lt_four : 2 * √2 < 4 := by
  rw [← f_zero, ← f_three]
  exact strictMonoOn_f Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)

/-- log 4 - log 2√2 = log √2 = (log 2)/2。 -/
theorem log_four_sub_log : Real.log 4 - Real.log (2 * √2) = Real.log 2 / 2 := by
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- (1) (ナ) g(x) = 3(x² - 8)/(2x)，(ニ) g(x) の定義域は x ≧ 2√2。 -/
theorem part1 {g : ℝ → ℝ} (hg : IsInverse g) :
    (∀ x ∈ domain, g x = 3 * (x ^ 2 - 8) / (2 * x)) ∧ domain = Set.Ici (2 * √2) :=
  ⟨fun _ hx ↦ eq_of_f_eq (hg.1 hx) (hg.2.2 hx), domain_eq⟩

/-- (2) (ヌ) ∫_{2√2}^4 g(x) dx = 6 - 6 log 2。 -/
theorem part2 {g : ℝ → ℝ} (hg : IsInverse g) :
    ∫ x in (2 * √2)..4, g x = 6 - 6 * Real.log 2 := by
  have hpos : (0 : ℝ) < 2 * √2 := by positivity
  have hI : Set.uIcc (2 * √2) 4 = Set.Icc (2 * √2) 4 := Set.uIcc_of_le two_mul_sqrt_two_lt_four.le
  -- g(x) = 3x/2 - 12/x
  have hcongr : ∫ x in (2 * √2)..4, g x = ∫ x in (2 * √2)..4, (3 / 2 * x - 12 * x⁻¹) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hI] at hx
    have hx0 : x ≠ 0 := (hpos.trans_le hx.1).ne'
    simp only [(part1 hg).1 x (domain_eq ▸ hx.1)]
    field_simp
    ring
  have hinv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) MeasureTheory.volume (2 * √2) 4 :=
    intervalIntegral.intervalIntegrable_inv (fun x hx ↦ (hpos.trans_le (hI ▸ hx).1).ne')
      continuousOn_id
  have hsq : (2 * √2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hcongr, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hinv.const_mul 12),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_inv_of_pos hpos (by norm_num), Real.log_div (by norm_num) hpos.ne',
    log_four_sub_log, hsq]
  ring

/-- (3) (ネ) ∫_0^3 f(x) dx = 6 + 6 log 2。 -/
theorem part3 : ∫ x in 0..3, f x = 6 + 6 * Real.log 2 := by
  obtain ⟨g, hg⟩ := exists_isInverse
  -- 図の面積から ∫_{2√2}^4 g(y) dy = 3・4 - ∫_0^3 f(x) dx
  have h := NyushiMath.integral_inverse (by norm_num : (0 : ℝ) ≤ 3) continuous_f.continuousOn
    (.inl (strictMonoOn_f.mono Set.Icc_subset_Ici_self)) fun x hx ↦ hg.2.1 hx.1
  rw [f_zero, f_three, part2 hg] at h
  linarith

namespace Alt.Substitution

/-- x = 3(t² - 8)/(2t) の微分：dx/dt = (3/2)(1 + 8/t²)（t > 0）。 -/
theorem hasDerivAt_inverse_formula {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ 3 * (t ^ 2 - 8) / (2 * t)) (3 / 2 * (1 + 8 / t ^ 2)) t := by
  have h := (((hasDerivAt_pow 2 t).sub_const 8).const_mul 3).div ((hasDerivAt_id' t).const_mul 2)
    (by positivity)
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- (3) 別解（t = f(x) と置換）：x = 3(t² - 8)/(2t)，dx = (3/2)(1 + 8/t²) dt から
∫_0^3 f(x) dx = ∫_{2√2}^4 (3/2)(t + 8/t) dt = 6 + 6 log 2。 -/
theorem part3 : ∫ x in 0..3, f x = 6 + 6 * Real.log 2 := by
  have hpos : (0 : ℝ) < 2 * √2 := by positivity
  have hI : Set.uIcc (2 * √2) 4 = Set.Icc (2 * √2) 4 := Set.uIcc_of_le two_mul_sqrt_two_lt_four.le
  have hne {t : ℝ} (ht : t ∈ Set.uIcc (2 * √2) 4) : 0 < t := hpos.trans_le (hI ▸ ht).1
  have hsq : (2 * √2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h := intervalIntegral.integral_comp_mul_deriv (g := f)
    (fun t ht ↦ hasDerivAt_inverse_formula (hne ht))
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_const.div
      (continuousOn_id.pow 2) fun t ht ↦ (pow_pos (hne ht) 2).ne'))) continuous_f
  rw [hsq, show 3 * ((8 : ℝ) - 8) / (2 * (2 * √2)) = 0 by simp,
    show 3 * ((4 : ℝ) ^ 2 - 8) / (2 * 4) = 3 by norm_num] at h
  have hcongr : ∫ t in (2 * √2)..4, (f ∘ fun t ↦ 3 * (t ^ 2 - 8) / (2 * t)) t *
      (3 / 2 * (1 + 8 / t ^ 2)) = ∫ t in (2 * √2)..4, (3 / 2 * t + 12 * t⁻¹) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht0 := (hne ht).ne'
    simp only [Function.comp_apply, (f_inverse_formula (hI ▸ ht).1).2]
    field_simp
    ring
  have hinv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) MeasureTheory.volume (2 * √2) 4 :=
    intervalIntegral.intervalIntegrable_inv (fun x hx ↦ (hne hx).ne') continuousOn_id
  rw [← h, hcongr, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hinv.const_mul 12),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_inv_of_pos hpos (by norm_num), Real.log_div (by norm_num) hpos.ne',
    log_four_sub_log, hsq]
  ring

end Alt.Substitution

namespace Alt.Antiderivative

/-- f の原始関数：x²/6 + (x/2)√(x²/9 + 8) + 12 log(x/3 + √(x²/9 + 8))（x ≧ 0）。 -/
theorem hasDerivAt_antiderivative {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x ↦ 1 / 6 * x ^ 2 + 1 / 2 * x * √(1 / 9 * x ^ 2 + 8) + 12 * Real.log (f x))
      (f x) x := by
  have hr : 0 < 1 / 9 * x ^ 2 + 8 := by positivity
  have hs : 0 < √(1 / 9 * x ^ 2 + 8) := Real.sqrt_pos.2 hr
  have hsq := Real.sq_sqrt hr.le
  have hf : 0 < 1 / 3 * x + √(1 / 9 * x ^ 2 + 8) := by positivity
  have h₁ := (((hasDerivAt_pow 2 x).const_mul (1 / 9)).add_const 8).sqrt hr.ne'
  have h₂ : HasDerivAt f _ x := ((hasDerivAt_id' x).const_mul (1 / 3)).add h₁
  refine ((((hasDerivAt_pow 2 x).const_mul (1 / 6)).add
    (((hasDerivAt_id' x).const_mul (1 / 2)).mul h₁)).add
      ((h₂.log hf.ne').const_mul 12)).congr_deriv ?_
  unfold f
  set s := √(1 / 9 * x ^ 2 + 8)
  have hlog : (1 / 3 * 1 + 1 / 9 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) / (2 * s)) / (1 / 3 * x + s) =
      1 / (3 * s) := by
    push_cast
    field_simp
    ring
  rw [hlog]
  push_cast
  field_simp
  linarith

/-- (3) 別解（原始関数）：f の原始関数を √(x² + a) の積分の公式
∫ √(x² + a) dx = (x√(x² + a) + a log(x + √(x² + a)))/2 から求める。 -/
theorem part3 : ∫ x in 0..3, f x = 6 + 6 * Real.log 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hasDerivAt_antiderivative
    (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ hx).1) (continuous_f.intervalIntegrable _ _),
    f_zero, f_three, show (1 / 9 * 3 ^ 2 + 8 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith [log_four_sub_log]

end Alt.Antiderivative

end NyushiMath.Keio.Y2025.Pharmacy.Problem03
