module

public import Mathlib

/-!
# 面積と定積分

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 2曲線で挟まれた図形の面積は「上 - 下」の定積分（Mathlib の `regionBetween` は開区間版）。
  y で積分する「右 - 左」の形も置く。
- 媒介変数表示の曲線 x = x(t), y = y(t)（x は増加，y ≥ 0）と x 軸で挟まれた図形の面積は
  ∫ y dx = ∫_a^b y(t) x'(t) dt。
- ベータ積分の公式と，その特別な場合の 1/3公式，1/6公式，1/12公式，1/30公式。
- 奇関数・偶関数の定積分：∫_{-a}^a (奇関数) dx = 0，∫_{-a}^a (偶関数) dx = 2∫_0^a (偶関数) dx。
  Mathlib には置換 x ↦ -x の `intervalIntegral.integral_comp_neg` だけがある。
- 円の一部の面積としての ∫√(r² - x²) dx：∫_{-r sin θ}^{r sin θ} = r²(θ + sin θ cos θ)，
  半円 ∫_{-r}^r = πr²/2，四分円 ∫_0^r = πr²/4（Mathlib には r = 1 の
  `integral_sqrt_one_sub_sq` だけがある）。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set

/-- 縦線集合 {(x, y) | x ∈ s, f(x) ≤ y ≤ g(x)} の面積は ∫_s max(g(x) - f(x), 0) dx。 -/
theorem volume_between_cc {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {s : Set ℝ}
    (hs : MeasurableSet s) :
    volume {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} =
      ∫⁻ x in s, ENNReal.ofReal (g x - f x) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_region_between_cc hf hg hs),
    ← lintegral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} = Icc (f x) (g x) := by
      ext y
      simp [hx]
    rw [this, Real.volume_Icc, indicator_of_mem hx]
  · have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ Icc (f p.1) (g p.1)} = ∅ := by
      ext y
      simp [hx]
    rw [this, measure_empty, indicator_of_notMem hx]

/-- a ≤ b で，a ≤ x ≤ b において f(x) ≤ g(x) のとき，2曲線 y = f(x), y = g(x) と
2直線 x = a, x = b で囲まれた図形の面積は ∫_a^b (g(x) - f(x)) dx。
縦線集合の面積 `volume_between_cc` で s = [a, b] の場合。 -/
theorem area_between {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {a b : ℝ}
    (hab : a ≤ b) (hfi : IntegrableOn f (Icc a b)) (hgi : IntegrableOn g (Icc a b))
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    (volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (f p.1) (g p.1)}).toReal =
      ∫ x in a..b, (g x - f x) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun x ↦ g x - f x :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ sub_nonneg.2 (hfg x hx)
  rw [volume_between_cc hf hg measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ g x - f x) (hgi.sub hfi) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- c ≤ d で，c ≤ y ≤ d において f(y) ≤ g(y) のとき，2曲線 x = f(y), x = g(y) と
2直線 y = c, y = d で囲まれた図形の面積は ∫_c^d (g(y) - f(y)) dy（y で積分する面積）。 -/
theorem area_between_y {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) {c d : ℝ}
    (hcd : c ≤ d) (hfi : IntegrableOn f (Icc c d)) (hgi : IntegrableOn g (Icc c d))
    (hfg : ∀ y ∈ Icc c d, f y ≤ g y) :
    (volume {p : ℝ × ℝ | p.2 ∈ Icc c d ∧ p.1 ∈ Icc (f p.2) (g p.2)}).toReal =
      ∫ y in c..d, (g y - f y) := by
  have hswap : {p : ℝ × ℝ | p.2 ∈ Icc c d ∧ p.1 ∈ Icc (f p.2) (g p.2)} =
      Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc c d ∧ p.2 ∈ Icc (f p.1) (g p.1)} := rfl
  rw [hswap, ← area_between hf hg hcd hfi hgi hfg, Measure.volume_eq_prod,
    (Measure.measurePreserving_swap).measure_preimage
      (measurableSet_region_between_cc hf hg measurableSet_Icc).nullMeasurableSet]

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

/-- 偶関数の定積分：f(-x) = f(x) で f が連続なら ∫_{-a}^a f(x) dx = 2∫_0^a f(x) dx。 -/
theorem integral_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (hc : Continuous f) (a : ℝ) :
    ∫ x in -a..a, f x = 2 * ∫ x in (0 : ℝ)..a, f x := by
  -- x = -t と置換すると ∫_{-a}^0 f(x) dx = ∫_0^a f(-t) dt = ∫_0^a f(t) dt。
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := a) f
  simp only [hf, neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← h]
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
  have h := integral_of_even (f := fun x ↦ √(r ^ 2 - x ^ 2)) (fun x ↦ by simp) (by fun_prop) r
  rw [integral_sqrt_sq_sub_sq_neg_self hr] at h
  linarith

/-- 媒介変数表示の曲線の下の面積：a ≤ b，x(t) は [a, b] で連続で a < t < b で x'(t) > 0，
y(t) は [a, b] で連続かつ 0 以上のとき，曲線 (x(t), y(t))（a ≤ t ≤ b）と x 軸で挟まれた図形
（各 t について点 (x(t), v)，0 ≤ v ≤ y(t) の全体）の面積は ∫ y dx = ∫_a^b y(t) x'(t) dt。 -/
theorem area_param {x x' y : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (hx' : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t) (hpos : ∀ t ∈ Ioo a b, 0 < x' t)
    (hy : ContinuousOn y (Icc a b)) (hy0 : ∀ t ∈ Icc a b, 0 ≤ y t) :
    (volume {p : ℝ × ℝ | ∃ t ∈ Icc a b, p.1 = x t ∧ 0 ≤ p.2 ∧ p.2 ≤ y t}).toReal =
      ∫ t in a..b, y t * x' t := by
  -- x は [a, b] で狭義単調増加で，[a, b] を [x(a), x(b)] の上へうつす。
  have hmono : StrictMonoOn x (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b) hx
    (by
      rw [interior_Icc]
      intro t ht
      rw [(hx' t ht).deriv]
      exact hpos t ht)
  have hX : x a ≤ x b := hmono.monotoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hsurj (u : ℝ) (hu : u ∈ Icc (x a) (x b)) : ∃ t ∈ Icc a b, x t = u :=
    intermediate_value_Icc hab hx hu
  have hxmem (t : ℝ) (ht : t ∈ Icc a b) : x t ∈ Icc (x a) (x b) :=
    ⟨hmono.monotoneOn (left_mem_Icc.2 hab) ht ht.1,
      hmono.monotoneOn ht (right_mem_Icc.2 hab) ht.2⟩
  -- [x(a), x(b)] への押し込み c と，x の逆関数 x⁻¹ = x⁻¹ ∘ c（外側は端点の値で延長）。
  let c : ℝ → ℝ := fun u ↦ max (x a) (min u (x b))
  have hc (u : ℝ) : c u ∈ Icc (x a) (x b) := ⟨le_max_left _ _, max_le hX (min_le_right _ _)⟩
  have hc_of (u : ℝ) (hu : u ∈ Icc (x a) (x b)) : c u = u := by
    simp only [c, min_eq_left hu.2, max_eq_right hu.1]
  have hc_mono : Monotone c := fun _ _ h ↦ max_le_max le_rfl (min_le_min h le_rfl)
  let xInv : ℝ → ℝ := fun u ↦ Function.invFunOn x (Icc a b) (c u)
  have hInv_mem (u : ℝ) : xInv u ∈ Icc a b := Function.invFunOn_mem (hsurj _ (hc u))
  have hx_inv (u : ℝ) : x (xInv u) = c u := Function.invFunOn_eq (hsurj _ (hc u))
  have hinv_x (t : ℝ) (ht : t ∈ Icc a b) : xInv (x t) = t := by
    apply hmono.injOn (hInv_mem _) ht
    rw [hx_inv, hc_of _ (hxmem t ht)]
  have hInv_mono : Monotone xInv := by
    intro u v huv
    by_contra! h
    have := hmono (hInv_mem v) (hInv_mem u) h
    rw [hx_inv, hx_inv] at this
    exact absurd (hc_mono huv) (not_le.2 this)
  -- 上側の境界 g(u) = y(x⁻¹(u))。y を [a, b] の外へ端点の値で延長した連続関数 ŷ を使う。
  let yExt : ℝ → ℝ := fun t ↦ y (max a (min t b))
  have hyExt : Continuous yExt := hy.comp_continuous (by fun_prop)
    fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  let g : ℝ → ℝ := fun u ↦ y (xInv u)
  have hg_eq : g = yExt ∘ xInv := by
    funext u
    simp only [g, yExt, Function.comp_apply, min_eq_left (hInv_mem u).2,
      max_eq_right (hInv_mem u).1]
  have hg_meas : Measurable g := hg_eq ▸ hyExt.measurable.comp hInv_mono.measurable
  have hg0 (u : ℝ) : 0 ≤ g u := hy0 _ (hInv_mem u)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  have hgi : IntegrableOn g (Icc (x a) (x b)) :=
    Measure.integrableOn_of_bounded (M := C) (by simp) hg_meas.aestronglyMeasurable
      (ae_of_all _ fun u ↦ hC _ (hInv_mem u))
  -- 図形は x(a) ≤ u ≤ x(b)，0 ≤ v ≤ g(u) と表せる。
  have hregion : {p : ℝ × ℝ | ∃ t ∈ Icc a b, p.1 = x t ∧ 0 ≤ p.2 ∧ p.2 ≤ y t} =
      {p : ℝ × ℝ | p.1 ∈ Icc (x a) (x b) ∧ p.2 ∈ Icc ((fun _ ↦ (0 : ℝ)) p.1) (g p.1)} := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨t, ht, rfl, h₀, h₁⟩
      exact ⟨hxmem t ht, h₀, by simp only [g, hinv_x t ht]; exact h₁⟩
    · rintro ⟨hu, h₀, h₁⟩
      exact ⟨xInv u, hInv_mem u, by rw [hx_inv, hc_of u hu], h₀, h₁⟩
  rw [hregion, area_between measurable_const hg_meas hX continuous_const.integrableOn_Icc hgi
    fun u _ ↦ hg0 u]
  simp only [sub_zero]
  -- 置換積分 u = x(t)。
  rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (hx.mono (by rw [uIcc_of_le hab])) (by simpa [min_eq_left hab, max_eq_right hab] using hx')
    (by simpa [min_eq_left hab, max_eq_right hab] using fun t ht ↦ (hpos t ht).le)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  simp only [Function.comp_apply, g, hinv_x t ht]

end NyushiMath
