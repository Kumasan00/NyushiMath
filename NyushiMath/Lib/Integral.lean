module

public import Mathlib

/-!
# 定積分

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- ベータ積分の公式と，その特別な場合の 1/3公式，1/6公式，1/12公式，1/30公式。
- 奇関数・偶関数の定積分：∫_{-a}^a (奇関数) dx = 0，∫_{-a}^a (偶関数) dx = 2∫_0^a (偶関数) dx。
  Mathlib には置換 x ↦ -x の `intervalIntegral.integral_comp_neg` だけがある。
- 円の一部の面積としての ∫√(r² - x²) dx：∫_{-r sin θ}^{r sin θ} = r²(θ + sin θ cos θ)，
  半円 ∫_{-r}^r = πr²/2，四分円 ∫_0^r = πr²/4（Mathlib には r = 1 の
  `integral_sqrt_one_sub_sq` だけがある）。
- 弓形の面積としての ∫_{r cos φ}^r 2√(r² - x²) dx = r²(φ - sin φ cos φ)（扇形 - 三角形）。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set

/-- ベータ積分の公式：∫_α^β (x - α)^m (β - x)^n dx = m! n!/(m + n + 1)! · (β - α)^(m + n + 1)。 -/
theorem integral_sub_pow_mul_sub_pow (α β : ℝ) (m n : ℕ) :
    ∫ x in α..β, (x - α) ^ m * (β - x) ^ n =
      m.factorial * n.factorial / (m + n + 1).factorial * (β - α) ^ (m + n + 1) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ m), integral_pow, sub_self,
      zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ]
    push_cast
    field_simp
  | succ n ih =>
    -- 部分積分：u = (β - x)^(n+1)，v = (x - α)^(m+1)/(m+1)。境界項は 0。
    have hu (x : ℝ) : HasDerivAt (fun x ↦ (β - x) ^ (n + 1))
        (-((n + 1 : ℕ) * (β - x) ^ n)) x := by
      convert ((hasDerivAt_id x).const_sub β).pow (n + 1) using 1
      · rfl
      · simp only [id_eq, Nat.add_sub_cancel]
        ring
    have hv (x : ℝ) : HasDerivAt (fun x ↦ (x - α) ^ (m + 1) / (m + 1 : ℕ)) ((x - α) ^ m) x := by
      convert (((hasDerivAt_id x).sub_const α).pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ) using 1
      · rfl
      · simp only [id_eq, Nat.add_sub_cancel]
        field_simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hu x) (fun x _ ↦ hv x)
      ((by fun_prop : Continuous fun x : ℝ ↦ -((n + 1 : ℕ) * (β - x) ^ n)).intervalIntegrable α β)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - α) ^ m).intervalIntegrable α β)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_div, mul_zero,
      zero_sub] at h
    have h2 : ∫ x in α..β, -((n + 1 : ℕ) * (β - x) ^ n) * ((x - α) ^ (m + 1) / (m + 1 : ℕ)) =
        -((n + 1 : ℕ) / (m + 1 : ℕ) * ∫ x in α..β, (x - α) ^ (m + 1) * (β - x) ^ n) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      congr 1
      ext x
      ring
    rw [show (fun x ↦ (x - α) ^ m * (β - x) ^ (n + 1)) =
      fun x ↦ (β - x) ^ (n + 1) * (x - α) ^ m from funext fun x ↦ mul_comm _ _, h, h2, ih,
      show m + 1 + n + 1 = m + (n + 1) + 1 by omega, Nat.factorial_succ m, Nat.factorial_succ n]
    push_cast
    field_simp

/-- 1/6公式：∫_α^β (x - α)(x - β) dx = -(β - α)³/6。ベータ積分の公式で m = n = 1 の場合。 -/
theorem integral_sub_mul_sub (α β : ℝ) :
    ∫ x in α..β, (x - α) * (x - β) = -(β - α) ^ 3 / 6 := by
  rw [show (fun x ↦ (x - α) * (x - β)) = fun x ↦ -((x - α) ^ 1 * (β - x) ^ 1) by ext; ring,
    intervalIntegral.integral_neg, integral_sub_pow_mul_sub_pow]
  simp [Nat.factorial]
  ring

/-- 1/3公式：∫_α^β (x - α)² dx = (β - α)³/3。ベータ積分の公式で m = 2，n = 0 の場合。 -/
theorem integral_sub_left_sq (α β : ℝ) :
    ∫ x in α..β, (x - α) ^ 2 = (β - α) ^ 3 / 3 := by
  rw [show (fun x ↦ (x - α) ^ 2) = fun x ↦ (x - α) ^ 2 * (β - x) ^ 0 by ext; ring,
    integral_sub_pow_mul_sub_pow]
  simp [Nat.factorial]
  ring

/-- 1/3公式：∫_α^β (x - β)² dx = (β - α)³/3。ベータ積分の公式で m = 0，n = 2 の場合。 -/
theorem integral_sub_right_sq (α β : ℝ) :
    ∫ x in α..β, (x - β) ^ 2 = (β - α) ^ 3 / 3 := by
  rw [show (fun x ↦ (x - β) ^ 2) = fun x ↦ (x - α) ^ 0 * (β - x) ^ 2 by ext; ring,
    integral_sub_pow_mul_sub_pow]
  simp [Nat.factorial]
  ring

/-- 1/12公式：∫_α^β (x - α)²(x - β) dx = -(β - α)⁴/12。ベータ積分の公式で m = 2，n = 1 の場合。 -/
theorem integral_sub_sq_mul_sub (α β : ℝ) :
    ∫ x in α..β, (x - α) ^ 2 * (x - β) = -(β - α) ^ 4 / 12 := by
  rw [show (fun x ↦ (x - α) ^ 2 * (x - β)) = fun x ↦ -((x - α) ^ 2 * (β - x) ^ 1) by ext; ring,
    intervalIntegral.integral_neg, integral_sub_pow_mul_sub_pow]
  simp [Nat.factorial]
  ring

/-- 1/12公式：∫_α^β (x - α)(x - β)² dx = (β - α)⁴/12。ベータ積分の公式で m = 1，n = 2 の場合。 -/
theorem integral_sub_mul_sub_sq (α β : ℝ) :
    ∫ x in α..β, (x - α) * (x - β) ^ 2 = (β - α) ^ 4 / 12 := by
  rw [show (fun x ↦ (x - α) * (x - β) ^ 2) = fun x ↦ (x - α) ^ 1 * (β - x) ^ 2 by ext; ring,
    integral_sub_pow_mul_sub_pow]
  simp [Nat.factorial]
  ring

/-- 1/30公式：∫_α^β (x - α)²(x - β)² dx = (β - α)⁵/30。ベータ積分の公式で m = n = 2 の場合。 -/
theorem integral_sub_sq_mul_sub_sq (α β : ℝ) :
    ∫ x in α..β, (x - α) ^ 2 * (x - β) ^ 2 = (β - α) ^ 5 / 30 := by
  rw [show (fun x ↦ (x - α) ^ 2 * (x - β) ^ 2) = fun x ↦ (x - α) ^ 2 * (β - x) ^ 2 by ext; ring,
    integral_sub_pow_mul_sub_pow]
  simp [Nat.factorial]
  ring

/-- 奇関数の定積分：f(-x) = -f(x) なら ∫_{-a}^a f(x) dx = 0。 -/
theorem integral_of_odd {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (a : ℝ) :
    ∫ x in -a..a, f x = 0 := by
  -- x = -t と置換すると ∫_{-a}^a f(x) dx = ∫_{-a}^a f(-t) dt = -∫_{-a}^a f(t) dt。
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  simp only [hf, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- 偶関数の定積分：f(-x) = f(x) で f が 0 から a まで積分可能なら
∫_{-a}^a f(x) dx = 2∫_0^a f(x) dx。 -/
theorem integral_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) {a : ℝ}
    (hi : IntervalIntegrable f volume 0 a) :
    ∫ x in -a..a, f x = 2 * ∫ x in (0 : ℝ)..a, f x := by
  -- x = -t と置換すると ∫_{-a}^0 f(x) dx = ∫_0^a f(-t) dt = ∫_0^a f(t) dt。
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := a) f
  simp only [hf, neg_zero] at h
  -- f は -a から 0 まででも積分可能（x = -t と置換）。
  have hi' : IntervalIntegrable f volume (-a) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, neg_neg, neg_zero]
    simpa only [hf] using hi.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi' hi, ← h]
  ring

open Real in
/-- 円の一部の面積：0 ≤ r，0 ≤ θ ≤ π/2 のとき
∫_{-r sin θ}^{r sin θ} √(r² - x²) dx = r²(θ + sin θ cos θ)（中心角 2θ の扇形と2つの直角三角形の面積の和）。
x = r sin φ と置換する。 -/
theorem integral_sqrt_sq_sub_sq {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 (π / 2)) :
    ∫ x in -(r * sin θ)..r * sin θ, √(r ^ 2 - x ^ 2) = r ^ 2 * (θ + sin θ * cos θ) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := -θ) (b := θ)
    (f := fun φ ↦ r * sin φ) (f' := fun φ ↦ r * cos φ) (g := fun x ↦ √(r ^ 2 - x ^ 2))
    (fun φ _ ↦ (hasDerivAt_sin φ).const_mul r) (by fun_prop) (by fun_prop)
  simp only [sin_neg, mul_neg] at h
  rw [← h]
  have hc : ∀ φ ∈ uIcc (-θ) θ,
      ((fun x ↦ √(r ^ 2 - x ^ 2)) ∘ fun φ ↦ r * sin φ) φ * (r * cos φ) = r ^ 2 * cos φ ^ 2 := by
    intro φ hφ
    rw [uIcc_of_le (by linarith [hθ.1])] at hφ
    have hcos : 0 ≤ cos φ :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, hθ.2], by linarith [hφ.2, hθ.2]⟩
    have : r ^ 2 - (r * sin φ) ^ 2 = (r * cos φ) ^ 2 := by
      nlinarith [sin_sq_add_cos_sq φ]
    simp only [Function.comp_apply]
    rw [this, Real.sqrt_sq (mul_nonneg hr hcos)]
    ring
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [cos_neg, sin_neg]
  ring

open Real in
/-- 半円の面積：0 ≤ r のとき ∫_{-r}^r √(r² - x²) dx = πr²/2。`integral_sqrt_sq_sub_sq` で θ = π/2 の場合。 -/
theorem integral_sqrt_sq_sub_sq_neg_self {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in -r..r, √(r ^ 2 - x ^ 2) = π * r ^ 2 / 2 := by
  have h := integral_sqrt_sq_sub_sq hr ⟨by positivity, le_rfl⟩
  rw [sin_pi_div_two, cos_pi_div_two, mul_one] at h
  rw [h]
  ring

open Real in
/-- 四分円の面積：0 ≤ r のとき ∫_0^r √(r² - x²) dx = πr²/4。半円の面積を偶関数の定積分で半分にする。 -/
theorem integral_sqrt_sq_sub_sq_zero {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in (0 : ℝ)..r, √(r ^ 2 - x ^ 2) = π * r ^ 2 / 4 := by
  have h := integral_of_even (f := fun x ↦ √(r ^ 2 - x ^ 2)) (fun x ↦ by simp)
    ((by fun_prop : Continuous fun x ↦ √(r ^ 2 - x ^ 2)).intervalIntegrable 0 r)
  rw [integral_sqrt_sq_sub_sq_neg_self hr] at h
  linarith

open Real in
/-- 弓形の面積：0 ≤ r，0 ≤ φ ≤ π のとき，半径 r の円の，中心からの距離 r cos φ の弦で切り取られる
弓形の面積 ∫_{r cos φ}^r 2√(r² - x²) dx は r²(φ - sin φ cos φ)（中心角 2φ の扇形から三角形を
除いたもの）。x = r cos u と置換する。 -/
theorem integral_sqrt_sq_sub_sq_cos {r φ : ℝ} (hr : 0 ≤ r) (hφ : φ ∈ Icc 0 π) :
    ∫ x in r * cos φ..r, 2 * √(r ^ 2 - x ^ 2) = r ^ 2 * (φ - sin φ * cos φ) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := φ) (b := 0)
    (f := fun u ↦ r * cos u) (f' := fun u ↦ -(r * sin u)) (g := fun x ↦ 2 * √(r ^ 2 - x ^ 2))
    (fun u _ ↦ by simpa using (hasDerivAt_cos u).const_mul r) (by fun_prop) (by fun_prop)
  simp only [cos_zero, mul_one] at h
  rw [← h]
  have hc : ∀ u ∈ uIcc φ 0,
      ((fun x ↦ 2 * √(r ^ 2 - x ^ 2)) ∘ fun u ↦ r * cos u) u * -(r * sin u) =
        -(2 * r ^ 2 * sin u ^ 2) := by
    intro u hu
    rw [uIcc_of_ge hφ.1] at hu
    have hs : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hφ.2)
    have : r ^ 2 - (r * cos u) ^ 2 = (r * sin u) ^ 2 := by
      nlinarith [sin_sq_add_cos_sq u]
    simp only [Function.comp_apply]
    rw [this, Real.sqrt_sq (mul_nonneg hr hs)]
    ring
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [sin_zero, cos_zero]
  ring

open Real in
/-- 弓形の面積（単位円）：0 ≤ φ ≤ π のとき ∫_{cos φ}^1 2√(1 - x²) dx = φ - sin φ cos φ。
`integral_sqrt_sq_sub_sq_cos` で r = 1 の場合。 -/
theorem integral_sqrt_one_sub_sq_cos {φ : ℝ} (hφ : φ ∈ Icc 0 π) :
    ∫ x in cos φ..1, 2 * √(1 - x ^ 2) = φ - sin φ * cos φ := by
  simpa using integral_sqrt_sq_sub_sq_cos zero_le_one hφ

end NyushiMath
