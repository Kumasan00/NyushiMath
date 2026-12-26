module

public import Mathlib
import NyushiMath.Lib.Antiderivative
import NyushiMath.Lib.InverseFunction

/-!
# 定積分

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- ベータ積分の公式と，その特別な場合の 1/3公式，1/6公式，1/12公式，1/30公式。
- 奇関数・偶関数の定積分：∫_{-a}^a (奇関数) dx = 0，∫_{-a}^a (偶関数) dx = 2∫_0^a (偶関数) dx。
  Mathlib には置換 x ↦ -x の `intervalIntegral.integral_comp_neg` だけがある。
- 円の一部の面積としての ∫√(r² - x²) dx：∫_{-r sin θ}^{r sin θ} = r²(θ + sin θ cos θ)，
  半円 ∫_{-r}^r = πr²/2（Mathlib には r = 1 の `integral_sqrt_one_sub_sq` だけがある）。
- 弓形の面積としての ∫_{r cos φ}^r 2√(r² - x²) dx = r²(φ - sin φ cos φ)（扇形 - 三角形）。
- 逆関数の積分 ∫_{f(a)}^{f(b)} f⁻¹(y) dy = b f(b) - a f(a) - ∫_a^b f(x) dx（長方形の面積から引く）。
  f の微分可能性は仮定しない。
- 逆関数の定積分の置換 ∫_{f(a)}^{f(b)} f⁻¹(y) dy = ∫_a^b x f'(x) dx。f⁻¹ の連続性は仮定しない
  （Mathlib の置換積分 `intervalIntegral.integral_comp_mul_deriv'` は被積分関数の連続性を要する）。
- e^{αx} sin βx・e^{αx} cos βx の定積分（原始関数は `NyushiMath.Lib.Antiderivative`）。
- xⁿ e^{cx}・xⁿ sin ωx・xⁿ cos ωx の部分積分（n についての漸化式）と，その特別な場合の
  ∫ x e^{cx} dx = [x e^{cx}/c - e^{cx}/c²]。Mathlib には sinⁿ x・cosⁿ x の漸化式
  （`integral_sin_pow` など）と一般の部分積分だけがある。
- xⁿ log x の定積分 [xⁿ⁺¹ log x/(n + 1) - xⁿ⁺¹/(n + 1)²] と，その特別な場合の
  ∫ x log x dx = [x² log x/2 - x²/4]。Mathlib には n = 0 の `integral_log` だけがある。
- x cos ωx・x sin ωx の定積分（xⁿ の場合で n = 0）と，その特別な場合（ω = 1）の
  ∫ x cos x dx = [x sin x + cos x]，∫ x sin x dx = [sin x - x cos x]。
- 区間の途中で式が変わる関数の定積分：a < x < b で f = f₁，b < x < c で f = f₂ なら
  ∫_a^c f(x) dx = ∫_a^b f₁(x) dx + ∫_b^c f₂(x) dx。端点・分点での f の値は問わず，f の可積分性も仮定しない。
- 絶対値を含む定積分は符号の変わる点で区間を分ける：∫_a^b |f(x)| dx = ∫_a^c f(x) dx - ∫_c^b f(x) dx
  （a ≤ x ≤ c で f ≥ 0，c ≤ x ≤ b で f ≤ 0。符号が逆の場合も）。
- ∫_a^b f'(x)/f(x) dx = log|f(b)| - log|f(a)| と，その特別な場合の ∫ tan x dx = -log|cos x| + C。
  Mathlib には f(x) = x の場合の `integral_inv` だけがある。
- ∫_a^b xⁿ√x dx = 2/(2n + 3) · (b^{n+1}√b - a^{n+1}√a) と，その特別な場合の
  ∫_a^b √x dx = (2/3)(b√b - a√a)。Mathlib には rpow の形の `integral_rpow` だけがある。
- 定積分で表された関数の微分 d/dx ∫_{g(x)}^{h(x)} f(t) dt = f(h(x)) h'(x) - f(g(x)) g'(x)。
  f は端点を含む開区間で連続ならよい（log t，1/t など）。Mathlib には端点の一方が定数の場合
  （`intervalIntegral.integral_hasDerivAt_right` など）だけがある。
- 凸な曲線の定積分と台形の面積の比較：下に凸なら ∫_a^b f(x) dx < (f(a) + f(b))(b - a)/2，上に凸なら
  逆向き。Mathlib の台形公式 `trapezoidal_integral` は誤差の絶対値の評価で，凸性から大小を出す形はない。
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

/-- 逆関数の積分（f が単調増加の場合）：`integral_inverse` で f が狭義単調増加の場合。
F(t) = ∫ₐᵗ f(x) dx + ∫_{f(a)}^{f(t)} g(y) dy - (t f(t) - a f(a)) が
|F(s) - F(t)| ≤ (s - t)(f(s) - f(t))（t ≤ s）を満たし，右微分係数が 0 なので定数であることから示す
（f の微分可能性は使わない）。 -/
private theorem integral_inverse_of_strictMonoOn {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b))
    (hg : ∀ x ∈ Icc a b, g (f x) = x) :
    ∫ y in f a..f b, g y = b * f b - a * f a - ∫ x in a..b, f x := by
  have hmem {t : ℝ} (ht : t ∈ Icc a b) : f t ∈ Icc (f a) (f b) :=
    ⟨hmono.monotoneOn ⟨le_rfl, hab⟩ ht ht.1, hmono.monotoneOn ht ⟨hab, le_rfl⟩ ht.2⟩
  -- f(t) ≤ y ≤ f(s) ならば t ≤ g(y) ≤ s（中間値の定理で y = f(x) となる x をとる）
  have hgI {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hts : t ≤ s) {y : ℝ}
      (hy : y ∈ Icc (f t) (f s)) : g y ∈ Icc t s := by
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hts (hf.mono (Icc_subset_Icc ht.1 hs.2)) hy
    rw [hg x ⟨ht.1.trans hx.1, hx.2.trans hs.2⟩]
    exact hx
  -- g は f(a) ≤ y ≤ f(b) で単調増加（逆関数の単調性）
  have hgmono : MonotoneOn g (Icc (f a) (f b)) :=
    (strictMonoOn_inverse_Icc hab hf hmono hg).1.monotoneOn
  have hfint {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
      IntervalIntegrable f volume t s :=
    (hf.mono (uIcc_subset_Icc ht hs)).intervalIntegrable
  have hgint {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
      IntervalIntegrable g volume (f t) (f s) :=
    (hgmono.mono (uIcc_subset_Icc (hmem ht) (hmem hs))).intervalIntegrable
  -- F(t) = ∫ₐᵗ f + ∫_{f(a)}^{f(t)} g - (t f(t) - a f(a)) について，t ≤ s ならば
  -- |F(s) - F(t)| ≤ (s - t)(f(s) - f(t))
  set F : ℝ → ℝ := fun t ↦ (∫ x in a..t, f x) + (∫ y in f a..f t, g y) - (t * f t - a * f a)
    with hF
  have hbound {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hts : t ≤ s) :
      |F s - F t| ≤ (s - t) * (f s - f t) := by
    have hfts : f t ≤ f s := hmono.monotoneOn ht hs hts
    have hsub : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
    have hdiff : F s - F t =
        (∫ x in t..s, f x) + (∫ y in f t..f s, g y) - (s * f s - t * f t) := by
      simp only [hF]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hfint ⟨le_rfl, hab⟩ ht)
          (hfint ht hs),
        ← intervalIntegral.integral_add_adjacent_intervals (hgint ⟨le_rfl, hab⟩ ht)
          (hgint ht hs)]
      ring
    have hf₁ : ∫ x in t..s, f x ≤ ∫ x in t..s, f s :=
      intervalIntegral.integral_mono_on hts (hfint ht hs) intervalIntegrable_const
        fun x hx ↦ hmono.monotoneOn (hsub hx) hs hx.2
    have hf₂ : ∫ x in t..s, f t ≤ ∫ x in t..s, f x :=
      intervalIntegral.integral_mono_on hts intervalIntegrable_const (hfint ht hs)
        fun x hx ↦ hmono.monotoneOn ht (hsub hx) hx.1
    have hg₁ : ∫ y in f t..f s, g y ≤ ∫ y in f t..f s, s :=
      intervalIntegral.integral_mono_on hfts (hgint ht hs) intervalIntegrable_const
        fun y hy ↦ (hgI ht hs hts hy).2
    have hg₂ : ∫ y in f t..f s, t ≤ ∫ y in f t..f s, g y :=
      intervalIntegral.integral_mono_on hfts intervalIntegrable_const (hgint ht hs)
        fun y hy ↦ (hgI ht hs hts hy).1
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hf₁ hf₂ hg₁ hg₂
    rw [hdiff, abs_le]
    constructor <;> nlinarith
  -- F は連続（Lipschitz）
  have hcont : ContinuousOn F (Icc a b) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := (f b - f a).toNNReal)
      fun s hs t ht ↦ ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (sub_nonneg.2 (hmem ⟨hab, le_rfl⟩).1)]
    have key {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) (hts : t ≤ s) :
        |F s - F t| ≤ (f b - f a) * |s - t| := by
      rw [abs_of_nonneg (sub_nonneg.2 hts), mul_comm]
      refine (hbound ht hs hts).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hts))
      linarith [(hmem ht).1, (hmem hs).2]
    rcases le_total t s with h | h
    · exact key ht hs h
    · rw [abs_sub_comm, abs_sub_comm s]
      exact key hs ht h
  -- F の右微分係数は 0
  have hderiv : ∀ x ∈ Ico a b, HasDerivWithinAt F 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
    have hc : ContinuousWithinAt f (Ici x) x :=
      ((hf x hxI).mono (Icc_subset_Icc hx.1 le_rfl)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hx.2)
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Icc_mem_nhdsGE hx.2, Metric.tendsto_nhds.1 hc ε hε] with s hs hfs
    have hsI : s ∈ Icc a b := ⟨hx.1.trans hs.1, hs.2⟩
    rw [Real.dist_eq, abs_lt] at hfs
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
    exact (hbound hxI hsI hs.1).trans (by nlinarith [sub_nonneg.2 hs.1])
  have h := constant_of_has_deriv_right_zero hcont hderiv b ⟨hab, le_rfl⟩
  simp only [hF, intervalIntegral.integral_same, sub_self, add_zero] at h
  linarith

/-- 逆関数の積分（∫ f⁻¹ を長方形の面積から引いて求める）：f が a ≤ x ≤ b で連続な狭義単調関数
（増加でも減少でもよい）で，g がその逆関数（a ≤ x ≤ b で g(f(x)) = x）のとき，
∫_{f(a)}^{f(b)} g(y) dy = b f(b) - a f(a) - ∫_a^b f(x) dx。f の微分可能性は仮定しない。 -/
theorem integral_inverse {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hmono : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b))
    (hg : ∀ x ∈ Icc a b, g (f x) = x) :
    ∫ y in f a..f b, g y = b * f b - a * f a - ∫ x in a..b, f x := by
  rcases hmono with hmono | hanti
  · exact integral_inverse_of_strictMonoOn hab hf hmono hg
  -- 減少のときは，増加関数 -f とその逆関数 y ↦ g(-y) に帰着する
  have h := integral_inverse_of_strictMonoOn (f := fun x ↦ -f x) (g := fun y ↦ g (-y)) hab
    hf.neg hanti.neg fun x hx ↦ by simp only [neg_neg, hg x hx]
  rw [intervalIntegral.integral_comp_neg (fun y ↦ g y), neg_neg, neg_neg,
    intervalIntegral.integral_symm, intervalIntegral.integral_neg] at h
  linarith

open Real in
/-- e^{αx} sin βx の定積分：α² + β² ≠ 0 のとき
∫_a^b e^{αx} sin βx dx = [e^{αx}(α sin βx - β cos βx)/(α² + β²)]_a^b。 -/
theorem integral_exp_mul_sin {α β : ℝ} (h : α ^ 2 + β ^ 2 ≠ 0) (a b : ℝ) :
    ∫ x in a..b, exp (α * x) * sin (β * x) =
      exp (α * b) * (α * sin (β * b) - β * cos (β * b)) / (α ^ 2 + β ^ 2) -
        exp (α * a) * (α * sin (β * a) - β * cos (β * a)) / (α ^ 2 + β ^ 2) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antideriv_exp_mul_sin h x)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)

open Real in
/-- e^{αx} cos βx の定積分：α² + β² ≠ 0 のとき
∫_a^b e^{αx} cos βx dx = [e^{αx}(α cos βx + β sin βx)/(α² + β²)]_a^b。 -/
theorem integral_exp_mul_cos {α β : ℝ} (h : α ^ 2 + β ^ 2 ≠ 0) (a b : ℝ) :
    ∫ x in a..b, exp (α * x) * cos (β * x) =
      exp (α * b) * (α * cos (β * b) + β * sin (β * b)) / (α ^ 2 + β ^ 2) -
        exp (α * a) * (α * cos (β * a) + β * sin (β * a)) / (α ^ 2 + β ^ 2) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_antideriv_exp_mul_cos h x)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)

open Real intervalIntegral in
/-- xⁿ e^{cx} の部分積分（漸化式）：c ≠ 0 のとき
∫_a^b xⁿ⁺¹ e^{cx} dx = [xⁿ⁺¹ e^{cx}/c]_a^b - ((n + 1)/c) ∫_a^b xⁿ e^{cx} dx。 -/
theorem integral_pow_succ_mul_exp_mul {c : ℝ} (hc : c ≠ 0) (n : ℕ) (a b : ℝ) :
    ∫ x in a..b, x ^ (n + 1) * exp (c * x) =
      (b ^ (n + 1) * exp (c * b) - a ^ (n + 1) * exp (c * a)) / c -
        (n + 1) / c * ∫ x in a..b, x ^ n * exp (c * x) := by
  have hv (x : ℝ) : HasDerivAt (fun x ↦ exp (c * x) / c) (exp (c * x)) x := by
    refine ((((hasDerivAt_id' x).const_mul c).exp).div_const c).congr_deriv ?_
    field_simp
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hasDerivAt_pow (n + 1) x) (fun x _ ↦ hv x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_const_mul]
  congr 1
  · ring
  · refine integral_congr fun x _ ↦ ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

open Real in
/-- x e^{cx} の定積分（部分積分）：c ≠ 0 のとき ∫_a^b x e^{cx} dx = [x e^{cx}/c - e^{cx}/c²]_a^b。
`integral_pow_succ_mul_exp_mul` で n = 0 の場合。 -/
theorem integral_mul_exp_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, x * exp (c * x) =
      (b * exp (c * b) / c - exp (c * b) / c ^ 2) -
        (a * exp (c * a) / c - exp (c * a) / c ^ 2) := by
  have h := integral_pow_succ_mul_exp_mul hc 0 a b
  simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero] at h
  rw [h, intervalIntegral.integral_comp_mul_left (fun x ↦ exp x) hc, integral_exp, smul_eq_mul]
  ring

open Real intervalIntegral in
/-- xⁿ sin ωx の部分積分（漸化式）：ω ≠ 0 のとき
∫_a^b xⁿ⁺¹ sin ωx dx = [-xⁿ⁺¹ cos ωx/ω]_a^b + ((n + 1)/ω) ∫_a^b xⁿ cos ωx dx。 -/
theorem integral_pow_succ_mul_sin_mul {ω : ℝ} (hω : ω ≠ 0) (n : ℕ) (a b : ℝ) :
    ∫ x in a..b, x ^ (n + 1) * sin (ω * x) =
      -(b ^ (n + 1) * cos (ω * b) - a ^ (n + 1) * cos (ω * a)) / ω +
        (n + 1) / ω * ∫ x in a..b, x ^ n * cos (ω * x) := by
  have hv (x : ℝ) : HasDerivAt (fun x ↦ -cos (ω * x) / ω) (sin (ω * x)) x := by
    refine ((((hasDerivAt_id' x).const_mul ω).cos).neg.div_const ω).congr_deriv ?_
    field_simp
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hasDerivAt_pow (n + 1) x) (fun x _ ↦ hv x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_const_mul, sub_eq_add_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  · ring
  · refine integral_congr fun x _ ↦ ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

open Real intervalIntegral in
/-- xⁿ cos ωx の部分積分（漸化式）：ω ≠ 0 のとき
∫_a^b xⁿ⁺¹ cos ωx dx = [xⁿ⁺¹ sin ωx/ω]_a^b - ((n + 1)/ω) ∫_a^b xⁿ sin ωx dx。 -/
theorem integral_pow_succ_mul_cos_mul {ω : ℝ} (hω : ω ≠ 0) (n : ℕ) (a b : ℝ) :
    ∫ x in a..b, x ^ (n + 1) * cos (ω * x) =
      (b ^ (n + 1) * sin (ω * b) - a ^ (n + 1) * sin (ω * a)) / ω -
        (n + 1) / ω * ∫ x in a..b, x ^ n * sin (ω * x) := by
  have hv (x : ℝ) : HasDerivAt (fun x ↦ sin (ω * x) / ω) (cos (ω * x)) x := by
    refine ((((hasDerivAt_id' x).const_mul ω).sin).div_const ω).congr_deriv ?_
    field_simp
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ ↦ hasDerivAt_pow (n + 1) x) (fun x _ ↦ hv x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_const_mul]
  congr 1
  · ring
  · refine integral_congr fun x _ ↦ ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

open Real in
/-- x cos ωx の定積分（部分積分）：ω ≠ 0 のとき
∫_a^b x cos ωx dx = [x sin ωx/ω + cos ωx/ω²]_a^b。`integral_pow_succ_mul_cos_mul` で n = 0 の場合。 -/
theorem integral_mul_cos_mul {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    ∫ x in a..b, x * cos (ω * x) =
      (b * sin (ω * b) / ω + cos (ω * b) / ω ^ 2) -
        (a * sin (ω * a) / ω + cos (ω * a) / ω ^ 2) := by
  have h := integral_pow_succ_mul_cos_mul hω 0 a b
  simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero] at h
  rw [h, intervalIntegral.integral_comp_mul_left (fun x ↦ sin x) hω, integral_sin, smul_eq_mul]
  ring

open Real in
/-- x sin ωx の定積分（部分積分）：ω ≠ 0 のとき
∫_a^b x sin ωx dx = [sin ωx/ω² - x cos ωx/ω]_a^b。`integral_pow_succ_mul_sin_mul` で n = 0 の場合。 -/
theorem integral_mul_sin_mul {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    ∫ x in a..b, x * sin (ω * x) =
      (sin (ω * b) / ω ^ 2 - b * cos (ω * b) / ω) -
        (sin (ω * a) / ω ^ 2 - a * cos (ω * a) / ω) := by
  have h := integral_pow_succ_mul_sin_mul hω 0 a b
  simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_zero] at h
  rw [h, intervalIntegral.integral_comp_mul_left (fun x ↦ cos x) hω, integral_cos, smul_eq_mul]
  ring

open Real in
/-- x cos x の定積分（部分積分）：∫_a^b x cos x dx = [x sin x + cos x]_a^b。
`integral_mul_cos_mul` で ω = 1 の場合。 -/
theorem integral_mul_cos (a b : ℝ) :
    ∫ x in a..b, x * cos x = (b * sin b + cos b) - (a * sin a + cos a) := by
  simpa using integral_mul_cos_mul one_ne_zero a b

open Real in
/-- x sin x の定積分（部分積分）：∫_a^b x sin x dx = [sin x - x cos x]_a^b。
`integral_mul_sin_mul` で ω = 1 の場合。 -/
theorem integral_mul_sin (a b : ℝ) :
    ∫ x in a..b, x * sin x = (sin b - b * cos b) - (sin a - a * cos a) := by
  simpa using integral_mul_sin_mul one_ne_zero a b

open Real in
/-- xⁿ log x の定積分（部分積分）：a，b > 0 のとき
∫_a^b xⁿ log x dx = [xⁿ⁺¹ log x/(n + 1) - xⁿ⁺¹/(n + 1)²]_a^b。 -/
theorem integral_pow_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∫ x in a..b, x ^ n * log x =
      (b ^ (n + 1) * log b / (n + 1) - b ^ (n + 1) / (n + 1) ^ 2) -
        (a ^ (n + 1) * log a / (n + 1) - a ^ (n + 1) / (n + 1) ^ 2) := by
  have h₀ : ∀ x ∈ uIcc a b, x ≠ 0 := fun x hx ↦ ((lt_min ha hb).trans_le hx.1).ne'
  have hi : ContinuousOn (fun x ↦ x ^ n * log x) (uIcc a b) :=
    (continuousOn_pow n).mul (continuousOn_log.mono fun x hx ↦ h₀ x hx)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ x ^ (n + 1) * log x / (n + 1) - x ^ (n + 1) / (n + 1) ^ 2) (fun x hx ↦ ?_)
    hi.intervalIntegrable
  have hx₀ := h₀ x hx
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  refine ((((hasDerivAt_pow (n + 1) x).mul (hasDerivAt_log hx₀)).div_const _).sub
    ((hasDerivAt_pow (n + 1) x).div_const _)).congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

open Real in
/-- x log x の定積分（部分積分）：a，b > 0 のとき ∫_a^b x log x dx = [x² log x/2 - x²/4]_a^b。
`integral_pow_mul_log` で n = 1 の場合。 -/
theorem integral_mul_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in a..b, x * log x =
      (b ^ 2 * log b / 2 - b ^ 2 / 4) - (a ^ 2 * log a / 2 - a ^ 2 / 4) := by
  have h := integral_pow_mul_log ha hb 1
  norm_num at h
  exact h

/-- 区間の途中で式が変わる関数の定積分：a ≤ b ≤ c で，a < x < b では f(x) = f₁(x)，b < x < c では
f(x) = f₂(x) のとき，∫_a^c f(x) dx = ∫_a^b f₁(x) dx + ∫_b^c f₂(x) dx（区間を分けてそれぞれの式で
積分する）。3つ以上に分けるときは，くり返し使う。 -/
theorem integral_eq_add_of_eqOn_Ioo {f f₁ f₂ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf₁ : IntervalIntegrable f₁ volume a b) (hf₂ : IntervalIntegrable f₂ volume b c)
    (h₁ : ∀ x ∈ Ioo a b, f x = f₁ x) (h₂ : ∀ x ∈ Ioo b c, f x = f₂ x) :
    ∫ x in a..c, f x = (∫ x in a..b, f₁ x) + ∫ x in b..c, f₂ x := by
  have h₁' : EqOn f f₁ (uIoo a b) := by rwa [uIoo_of_le hab]
  have h₂' : EqOn f f₂ (uIoo b c) := by rwa [uIoo_of_le hbc]
  rw [← intervalIntegral.integral_congr_uIoo h₁', ← intervalIntegral.integral_congr_uIoo h₂',
    intervalIntegral.integral_add_adjacent_intervals (hf₁.congr_uIoo h₁'.symm)
      (hf₂.congr_uIoo h₂'.symm)]

/-- 絶対値を含む定積分（符号が正から負に変わる場合）：a ≤ c ≤ b で，a ≤ x ≤ c では f(x) ≥ 0，
c ≤ x ≤ b では f(x) ≤ 0 のとき，x = c で区間を分けて
∫_a^b |f(x)| dx = ∫_a^c f(x) dx - ∫_c^b f(x) dx。 -/
theorem integral_abs_of_nonneg_of_nonpos {f : ℝ → ℝ} {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IntervalIntegrable f volume a b) (h₁ : ∀ x ∈ Icc a c, 0 ≤ f x)
    (h₂ : ∀ x ∈ Icc c b, f x ≤ 0) :
    ∫ x in a..b, |f x| = (∫ x in a..c, f x) - ∫ x in c..b, f x := by
  have hc : c ∈ uIcc a b := by rw [uIcc_of_le (hac.trans hcb)]; exact ⟨hac, hcb⟩
  have hi {s t : ℝ} (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
      IntervalIntegrable (fun x ↦ |f x|) volume s t :=
    hf.abs.mono_set (uIcc_subset_uIcc hs ht)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi left_mem_uIcc hc)
    (hi hc right_mem_uIcc), sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx ↦ abs_of_nonneg (h₁ x ?_)
    rwa [uIcc_of_le hac] at hx
  · refine intervalIntegral.integral_congr fun x hx ↦ abs_of_nonpos (h₂ x ?_)
    rwa [uIcc_of_le hcb] at hx

/-- 絶対値を含む定積分（符号が負から正に変わる場合）：a ≤ c ≤ b で，a ≤ x ≤ c では f(x) ≤ 0，
c ≤ x ≤ b では f(x) ≥ 0 のとき，x = c で区間を分けて
∫_a^b |f(x)| dx = -∫_a^c f(x) dx + ∫_c^b f(x) dx。`integral_abs_of_nonneg_of_nonpos` を -f に
使ったもの。 -/
theorem integral_abs_of_nonpos_of_nonneg {f : ℝ → ℝ} {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : IntervalIntegrable f volume a b) (h₁ : ∀ x ∈ Icc a c, f x ≤ 0)
    (h₂ : ∀ x ∈ Icc c b, 0 ≤ f x) :
    ∫ x in a..b, |f x| = -(∫ x in a..c, f x) + ∫ x in c..b, f x := by
  have h := integral_abs_of_nonneg_of_nonpos (f := fun x ↦ -f x) hac hcb hf.neg
    (fun x hx ↦ neg_nonneg.2 (h₁ x hx)) fun x hx ↦ neg_nonpos.2 (h₂ x hx)
  simp only [abs_neg, intervalIntegral.integral_neg] at h
  rw [h]
  ring

open Real in
/-- ∫ f'(x)/f(x) dx = log|f(x)| + C の定積分：a, b の間で f が微分可能で f' が連続，f(x) ≠ 0 のとき
∫_a^b f'(x)/f(x) dx = log|f(b)| - log|f(a)|。 -/
theorem integral_deriv_div_self {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hf' : ContinuousOn f' (uIcc a b))
    (h0 : ∀ x ∈ uIcc a b, f x ≠ 0) :
    ∫ x in a..b, f' x / f x = log |f b| - log |f a| := by
  -- f(x) の符号で分けて |f(x)| を微分し，log は正の数 |f(x)| にだけ使う
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x ↦ log |f x|) (f' x / f x) x := by
    intro x hx
    rcases (h0 x hx).lt_or_gt with hneg | hpos
    · have h := ((hasDerivAt_abs_neg hneg).comp x (hf x hx)).log (abs_pos.2 (h0 x hx)).ne'
      simp only [Function.comp_apply, abs_of_neg hneg] at h
      convert h using 1
      field_simp
    · have h := ((hasDerivAt_abs_pos hpos).comp x (hf x hx)).log (abs_pos.2 (h0 x hx)).ne'
      simp only [Function.comp_apply, abs_of_pos hpos, one_mul] at h
      exact h
  have hc : ContinuousOn f (uIcc a b) := fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf'.div hc h0).intervalIntegrable

open Real in
/-- tan x の定積分：a, b の間で cos x ≠ 0 のとき ∫_a^b tan x dx = -log|cos b| + log|cos a|
（∫ tan x dx = -log|cos x| + C）。`integral_deriv_div_self` で f(x) = cos x の場合。 -/
theorem integral_tan {a b : ℝ} (h : ∀ x ∈ uIcc a b, cos x ≠ 0) :
    ∫ x in a..b, tan x = -log |cos b| + log |cos a| := by
  have h' := integral_deriv_div_self (fun x _ ↦ hasDerivAt_cos x) continuous_sin.neg.continuousOn h
  rw [intervalIntegral.integral_congr (g := fun x ↦ -(-sin x / cos x))
    fun x _ ↦ by rw [tan_eq_sin_div_cos]; ring, intervalIntegral.integral_neg, h']
  ring

open Real in
/-- xⁿ√x の定積分：0 ≤ a，0 ≤ b のとき
∫_a^b xⁿ√x dx = 2/(2n + 3) · (b^{n+1}√b - a^{n+1}√a)（xⁿ√x = x^{n + 1/2} の原始関数
x^{n + 3/2}/(n + 3/2)）。 -/
theorem integral_pow_mul_sqrt (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x in a..b, x ^ n * √x = 2 / (2 * n + 3) * (b ^ (n + 1) * √b - a ^ (n + 1) * √a) := by
  have hpos : ∀ x ∈ uIcc a b, 0 ≤ x := fun x hx ↦ (le_min ha hb).trans hx.1
  -- x ≥ 0 で xⁿ√x = x^{n + 1/2}
  have hrpow (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ ((m : ℝ) + 1 / 2) = x ^ m * √x := by
    rw [rpow_add' hx (by positivity), rpow_natCast, sqrt_eq_rpow]
  have hrpow' {x : ℝ} (hx : 0 ≤ x) : x ^ ((n : ℝ) + 1 / 2 + 1) = x ^ (n + 1) * √x := by
    rw [show (n : ℝ) + 1 / 2 + 1 = ((n + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
    exact hrpow (n + 1) hx
  rw [intervalIntegral.integral_congr fun x hx ↦ (hrpow n (hpos x hx)).symm,
    integral_rpow (Or.inl (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])), hrpow' hb, hrpow' ha]
  field_simp
  ring

open Real in
/-- √x の定積分：0 ≤ a，0 ≤ b のとき ∫_a^b √x dx = (2/3)(b√b - a√a)。
`integral_pow_mul_sqrt` で n = 0 の場合。 -/
theorem integral_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ x in a..b, √x = 2 / 3 * (b * √b - a * √a) := by
  simpa using integral_pow_mul_sqrt 0 ha hb

/-- 逆関数の定積分の置換：f が a ≤ x ≤ b で微分可能な狭義単調関数（増加でも減少でもよい）で
f' が積分可能，g がその逆関数（a ≤ x ≤ b で g(f(x)) = x）のとき，y = f(x) と置換して
∫_{f(a)}^{f(b)} g(y) dy = ∫_a^b x f'(x) dx。g の連続性は仮定しない（`integral_inverse` と
部分積分 ∫_a^b x f'(x) dx = b f(b) - a f(a) - ∫_a^b f(x) dx から示す）。 -/
theorem integral_inverse_eq_integral_mul_deriv {f f' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hf' : IntervalIntegrable f' volume a b)
    (hmono : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b))
    (hg : ∀ x ∈ Icc a b, g (f x) = x) :
    ∫ y in f a..f b, g y = ∫ x in a..b, x * f' x := by
  have hd' : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x := by
    rw [uIcc_of_le hab]
    exact hd
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun x ↦ x)
    (u' := fun _ ↦ 1) (fun x _ ↦ hasDerivAt_id' x) hd' intervalIntegrable_const hf'
  rw [integral_inverse hab (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) hmono hg, h]
  simp

/-- 定積分で表された関数の微分：f が開区間 s で連続で，g, h が x で微分可能，g(x), h(x) が s に
入るとき d/dx ∫_{g(x)}^{h(x)} f(t) dt = f(h(x)) h'(x) - f(g(x)) g'(x)。s は半直線・ℝ 全体でもよい
（log t なら t > 0）。 -/
theorem hasDerivAt_integral_comp_of_continuousOn {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hs' : s.OrdConnected) (hf : ContinuousOn f s) {g h : ℝ → ℝ} {g' h' x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) (hgx : g x ∈ s) (hhx : h x ∈ s) :
    HasDerivAt (fun x ↦ ∫ t in g x..h x, f t) (f (h x) * h' - f (g x) * g') x := by
  -- s の2点の間で f は積分可能
  have hint {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : IntervalIntegrable f volume a b :=
    (hf.mono (hs'.uIcc_subset ha hb)).intervalIntegrable
  -- c = g(x)，F(y) = ∫_c^y f(t) dt とおくと，s 上で F'(y) = f(y)
  have hF {y : ℝ} (hy : y ∈ s) : HasDerivAt (fun y ↦ ∫ t in g x..y, f t) (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hint hgx hy)
      (hf.stronglyMeasurableAtFilter hs y hy) (hf.continuousAt (hs.mem_nhds hy))
  -- x の近くの y では g(y), h(y) ∈ s で，∫_{g(y)}^{h(y)} f(t) dt = F(h(y)) - F(g(y))
  have e : (fun y ↦ ∫ t in g y..h y, f t) =ᶠ[nhds x]
      fun y ↦ (∫ t in g x..h y, f t) - ∫ t in g x..g y, f t := by
    filter_upwards [hg.continuousAt.eventually_mem (hs.mem_nhds hgx),
      hh.continuousAt.eventually_mem (hs.mem_nhds hhx)] with y hgy hhy
    rw [intervalIntegral.integral_interval_sub_left (hint hgx hhy) (hint hgx hgy)]
  exact (((hF hhx).comp x hh).sub ((hF hgx).comp x hg)).congr_of_eventuallyEq e

/-- 定積分で表された関数の微分（f が ℝ 全体で連続な場合）：g, h が x で微分可能なとき
d/dx ∫_{g(x)}^{h(x)} f(t) dt = f(h(x)) h'(x) - f(g(x)) g'(x)。
`hasDerivAt_integral_comp_of_continuousOn` で s = ℝ の場合。 -/
theorem hasDerivAt_integral_comp {f : ℝ → ℝ} (hf : Continuous f) {g h : ℝ → ℝ} {g' h' x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun x ↦ ∫ t in g x..h x, f t) (f (h x) * h' - f (g x) * g') x :=
  hasDerivAt_integral_comp_of_continuousOn isOpen_univ ordConnected_univ hf.continuousOn hg hh
    (mem_univ _) (mem_univ _)

/-- 凸な曲線の定積分と台形の面積の比較（下に凸）：a < b で f が a ≤ x ≤ b で連続かつ狭義に下に凸のとき，
a < x < b で曲線 y = f(x) は両端を結ぶ線分（弦）より下にあるので，∫_a^b f(x) dx は台形の面積
(f(a) + f(b))(b - a)/2 より小さい。 -/
theorem integral_lt_trapezoid {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictConvexOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) :
    ∫ x in a..b, f x < (f a + f b) * (b - a) / 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hchord (x : ℝ) (hx : x ∈ Ioo a b) :
      f x < (f b - f a) / (b - a) * (x - a) + f a := by
    have h := hf.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.ne
      (div_pos (sub_pos.2 hx.2) hba) (div_pos (sub_pos.2 hx.1) hba)
      (by field_simp; ring)
    simp only [smul_eq_mul] at h
    have hx' : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
      field_simp
      ring
    rw [hx'] at h
    refine h.trans_eq ?_
    field_simp
    ring
  have hle (x : ℝ) (hx : x ∈ Ioc a b) :
      f x ≤ (f b - f a) / (b - a) * (x - a) + f a := by
    rcases hx.2.eq_or_lt with rfl | hxb
    · rw [div_mul_cancel₀ _ hba.ne']
      linarith
    · exact (hchord x ⟨hx.1, hxb⟩).le
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  refine (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab hc
    (by fun_prop) hle ⟨_, Ioo_subset_Icc_self hmid, hchord _ hmid⟩).trans_eq ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-- 凸な曲線の定積分と台形の面積の比較（上に凸）：a < b で f が a ≤ x ≤ b で連続かつ狭義に上に凸のとき，
a < x < b で曲線 y = f(x) は両端を結ぶ線分（弦）より上にあるので，∫_a^b f(x) dx は台形の面積
(f(a) + f(b))(b - a)/2 より大きい。`integral_lt_trapezoid` を -f に使った場合。 -/
theorem trapezoid_lt_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : StrictConcaveOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) :
    (f a + f b) * (b - a) / 2 < ∫ x in a..b, f x := by
  have h := integral_lt_trapezoid hab hf.neg hc.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h
  linarith

end NyushiMath
