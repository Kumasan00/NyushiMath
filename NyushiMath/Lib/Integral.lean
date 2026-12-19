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
- 逆関数の積分 ∫_{f(a)}^{f(b)} f⁻¹(y) dy = b f(b) - a f(a) - ∫_a^b f(x) dx（長方形の面積から引く）。
  f の微分可能性は仮定しない。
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

/-- 逆関数の積分（f が単調増加の場合）：`integral_inverse` で f が狭義単調増加の場合。
F(t) = ∫ₐᵗ f(x) dx + ∫_{f(a)}^{f(t)} g(y) dy - (t f(t) - a f(a)) が
|F(s) - F(t)| ≤ (s - t)(f(s) - f(t))（t ≤ s）を満たし，右微分係数が 0 なので定数であることから示す
（f の微分可能性は使わない）。 -/
theorem integral_inverse_of_strictMonoOn {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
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
  -- g は f(a) ≤ y ≤ f(b) で単調増加
  have hgmono : MonotoneOn g (Icc (f a) (f b)) := by
    intro y₁ hy₁ y₂ hy₂ hy
    obtain ⟨x₁, hx₁, rfl⟩ := intermediate_value_Icc hab hf hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := intermediate_value_Icc hab hf hy₂
    rw [hg x₁ hx₁, hg x₂ hx₂]
    exact (hmono.le_iff_le hx₁ hx₂).1 hy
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

/-- 逆関数の積分（原点を通る場合）：f が 0 ≤ x ≤ b で連続な狭義単調関数で f(0) = 0，g がその
逆関数のとき，∫_0^{f(b)} g(y) dy = b f(b) - ∫_0^b f(x) dx。`integral_inverse` で a = 0，f(0) = 0 の
場合。 -/
theorem integral_inverse_zero {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ContinuousOn f (Icc 0 b))
    (hmono : StrictMonoOn f (Icc 0 b) ∨ StrictAntiOn f (Icc 0 b)) (hf0 : f 0 = 0)
    (hg : ∀ x ∈ Icc 0 b, g (f x) = x) :
    ∫ y in (0 : ℝ)..f b, g y = b * f b - ∫ x in (0 : ℝ)..b, f x := by
  have h := integral_inverse hb hf hmono hg
  rw [hf0, zero_mul, sub_zero] at h
  exact h

end NyushiMath
