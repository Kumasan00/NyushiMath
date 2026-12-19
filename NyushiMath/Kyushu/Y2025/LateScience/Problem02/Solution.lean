module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem02

open Filter Topology Set Real
open scoped ContDiff

/-- g，h の条件：0 ≤ 3x ≤ 1 で連続，0 < 3x < 1 で何回でも微分可能，0 ≤ 3x ≤ 1 で
sin(g(x)) = cos(h(x)) = 3x，g(0) = 0，h(0) = π/2，-π/2 ≤ g(x) ≤ π/2，0 ≤ h(x) ≤ π。 -/
def IsGH (g h : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc 0 (1 / 3)) ∧ ContinuousOn h (Icc 0 (1 / 3)) ∧
    ContDiffOn ℝ ∞ g (Ioo 0 (1 / 3)) ∧ ContDiffOn ℝ ∞ h (Ioo 0 (1 / 3)) ∧
    (∀ x ∈ Icc (0 : ℝ) (1 / 3), sin (g x) = 3 * x ∧ cos (h x) = 3 * x) ∧
    g 0 = 0 ∧ h 0 = π / 2 ∧
    (∀ x ∈ Icc (0 : ℝ) (1 / 3), g x ∈ Icc (-(π / 2)) (π / 2) ∧ h x ∈ Icc 0 π)

/-- f(x) = g(x)h(x)（0 < 3x < 1 上の関数として使う）。 -/
def f (g h : ℝ → ℝ) (x : ℝ) : ℝ := g x * h x

/-- 数列 {aₙ} の条件：n ≥ 1 で aₙ = lim_{x→+0} f⁽ⁿ⁾(x)（極限が存在して aₙ に等しい）。 -/
def IsA (g h : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ n, 1 ≤ n → Tendsto (iteratedDeriv n (f g h)) (𝓝[>] 0) (𝓝 (a n))

/-- 条件を満たす g，h が存在する：g(x) = arcsin 3x，h(x) = arccos 3x。 -/
theorem exists_isGH : ∃ g h, IsGH g h := by
  have hc : Continuous fun x : ℝ ↦ 3 * x := continuous_const.mul continuous_id
  refine ⟨fun x ↦ arcsin (3 * x), fun x ↦ arccos (3 * x), (continuous_arcsin.comp hc).continuousOn,
    (continuous_arccos.comp hc).continuousOn, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · intro x hx
    exact ((contDiffAt_arcsin (by intro h; change 3 * x = -1 at h; linarith [hx.1])
      (by intro h; change 3 * x = 1 at h; linarith [hx.2])).comp x
      (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  · intro x hx
    exact ((contDiffAt_arccos (by intro h; change 3 * x = -1 at h; linarith [hx.1])
      (by intro h; change 3 * x = 1 at h; linarith [hx.2])).comp x
      (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt
  · intro x hx
    exact ⟨sin_arcsin (by linarith [hx.1]) (by linarith [hx.2]),
      cos_arccos (by linarith [hx.1]) (by linarith [hx.2])⟩
  · intro x _
    exact ⟨⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩, ⟨arccos_nonneg _, arccos_le_pi _⟩⟩

/-- 0 < 3x < 1 のとき 1 - 9x² > 0。 -/
theorem one_sub_nine_mul_sq_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) : 0 < 1 - 9 * x ^ 2 := by
  nlinarith [hx.1, hx.2]

/-- sin(g(x)) = 3x を微分して g'(x)cos(g(x)) = 3，cos(g(x)) = √(1 - 9x²) > 0 より
g'(x) = 3/√(1 - 9x²)。 -/
theorem hasDerivAt_g {g h : ℝ → ℝ} (hgh : IsGH g h) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt g (3 / √(1 - 9 * x ^ 2)) x := by
  obtain ⟨-, -, hg, -, hsc, -, -, hr⟩ := hgh
  have hxI : x ∈ Icc (0 : ℝ) (1 / 3) := Ioo_subset_Icc_self hx
  have hd : DifferentiableAt ℝ g x :=
    (hg.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have h₁ : HasDerivAt (fun y ↦ sin (g y)) (cos (g x) * deriv g x) x := hd.hasDerivAt.sin
  have h₂ : HasDerivAt (fun y ↦ sin (g y)) 3 x := by
    have : HasDerivAt (fun y : ℝ ↦ 3 * y) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hsc y (Ioo_subset_Icc_self hy)).1
  have hc : cos (g x) = √(1 - 9 * x ^ 2) := by
    rw [cos_eq_sqrt_one_sub_sin_sq (hr x hxI).1.1 (hr x hxI).1.2, (hsc x hxI).1]
    congr 1
    ring
  have hpos : 0 < √(1 - 9 * x ^ 2) := Real.sqrt_pos.2 (one_sub_nine_mul_sq_pos hx)
  have h₃ := h₁.unique h₂
  rw [hc] at h₃
  have : deriv g x = 3 / √(1 - 9 * x ^ 2) := by
    rw [← h₃]
    field_simp
  rw [← this]
  exact hd.hasDerivAt

/-- cos(h(x)) = 3x を微分して -h'(x)sin(h(x)) = 3，sin(h(x)) = √(1 - 9x²) > 0 より
h'(x) = -3/√(1 - 9x²)。 -/
theorem hasDerivAt_h {g h : ℝ → ℝ} (hgh : IsGH g h) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt h (-3 / √(1 - 9 * x ^ 2)) x := by
  obtain ⟨-, -, -, hh, hsc, -, -, hr⟩ := hgh
  have hxI : x ∈ Icc (0 : ℝ) (1 / 3) := Ioo_subset_Icc_self hx
  have hd : DifferentiableAt ℝ h x :=
    (hh.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have h₁ : HasDerivAt (fun y ↦ cos (h y)) (-sin (h x) * deriv h x) x := hd.hasDerivAt.cos
  have h₂ : HasDerivAt (fun y ↦ cos (h y)) 3 x := by
    have : HasDerivAt (fun y : ℝ ↦ 3 * y) 3 x := by simpa using (hasDerivAt_id x).const_mul 3
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hsc y (Ioo_subset_Icc_self hy)).2
  have hs : sin (h x) = √(1 - 9 * x ^ 2) := by
    rw [sin_eq_sqrt_one_sub_cos_sq (hr x hxI).2.1 (hr x hxI).2.2, (hsc x hxI).2]
    congr 1
    ring
  have hpos : 0 < √(1 - 9 * x ^ 2) := Real.sqrt_pos.2 (one_sub_nine_mul_sq_pos hx)
  have h₃ := h₁.unique h₂
  rw [hs] at h₃
  have : deriv h x = -3 / √(1 - 9 * x ^ 2) := by
    rw [← h₃]
    field_simp
  rw [← this]
  exact hd.hasDerivAt

/-- f'(x) = g'(x)h(x) + g(x)h'(x) = 3(h(x) - g(x))/√(1 - 9x²)，
すなわち √(1 - 9x²)f'(x) = 3(h(x) - g(x))。 -/
theorem sqrt_mul_deriv_f {g h : ℝ → ℝ} (hgh : IsGH g h) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) :
    √(1 - 9 * x ^ 2) * deriv (f g h) x = 3 * (h x - g x) := by
  have hpos : 0 < √(1 - 9 * x ^ 2) := Real.sqrt_pos.2 (one_sub_nine_mul_sq_pos hx)
  have hd := ((hasDerivAt_g hgh hx).mul (hasDerivAt_h hgh hx)).deriv
  rw [show f g h = g * h from rfl, hd]
  field_simp
  ring

/-- f は 0 < 3x < 1 で何回でも微分可能なので，各 f⁽ᵏ⁾ はそこで微分可能。 -/
theorem differentiableAt_iteratedDeriv {g h : ℝ → ℝ} (hgh : IsGH g h) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) : DifferentiableAt ℝ (iteratedDeriv k (f g h)) x := by
  have hF : ContDiffOn ℝ ∞ (f g h) (Ioo 0 (1 / 3)) := hgh.2.2.1.mul hgh.2.2.2.1
  have hD := hF.differentiableOn_iteratedDerivWithin (m := k)
    (by exact_mod_cast ENat.natCast_lt_top k) (uniqueDiffOn_Ioo 0 (1 / 3))
  have : DifferentiableOn ℝ (iteratedDeriv k (f g h)) (Ioo 0 (1 / 3)) :=
    hD.congr fun y hy ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  exact this.differentiableAt (isOpen_Ioo.mem_nhds hx)

/-- f⁽ᵏ⁾ の導関数は f⁽ᵏ⁺¹⁾（0 < 3x < 1）。 -/
theorem hasDerivAt_iteratedDeriv {g h : ℝ → ℝ} (hgh : IsGH g h) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt (iteratedDeriv k (f g h)) (iteratedDeriv (k + 1) (f g h) x) x := by
  rw [iteratedDeriv_succ]
  exact (differentiableAt_iteratedDeriv hgh k hx).hasDerivAt

/-- √(1 - 9x²)f'(x) = 3(h(x) - g(x)) を微分して
-9xf'(x)/√(1 - 9x²) + √(1 - 9x²)f''(x) = -18/√(1 - 9x²)，
両辺に √(1 - 9x²) を掛けて (9x² - 1)f''(x) + 9xf'(x) = 18。 -/
theorem ode {g h : ℝ → ℝ} (hgh : IsGH g h) :
    ∀ x ∈ Ioo (0 : ℝ) (1 / 3),
      (9 * x ^ 2 - 1) * iteratedDeriv 2 (f g h) x + 9 * x * iteratedDeriv 1 (f g h) x = 18 := by
  intro x hx
  have hp := one_sub_nine_mul_sq_pos hx
  have hpos : 0 < √(1 - 9 * x ^ 2) := Real.sqrt_pos.2 hp
  have hs : HasDerivAt (fun y ↦ √(1 - 9 * y ^ 2)) (-(9 * (2 * x)) / (2 * √(1 - 9 * x ^ 2))) x := by
    convert (((hasDerivAt_pow 2 x).const_mul 9).const_sub 1).sqrt hp.ne' using 1
    norm_num
  have hF1 := hasDerivAt_iteratedDeriv hgh 1 hx
  rw [iteratedDeriv_one] at hF1
  have h₁ := hs.mul hF1
  have h₂ : HasDerivAt (fun y ↦ √(1 - 9 * y ^ 2) * deriv (f g h) y)
      (3 * (-3 / √(1 - 9 * x ^ 2) - 3 / √(1 - 9 * x ^ 2))) x := by
    refine (((hasDerivAt_h hgh hx).sub (hasDerivAt_g hgh hx)).const_mul 3).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact sqrt_mul_deriv_f hgh hy
  have h₃ := h₁.unique h₂
  have hsq : √(1 - 9 * x ^ 2) ^ 2 = 1 - 9 * x ^ 2 := Real.sq_sqrt hp.le
  rw [iteratedDeriv_one]
  rw [show 1 + 1 = 2 from rfl] at h₃
  field_simp at h₃
  linear_combination -h₃ + iteratedDeriv 2 (f g h) x * hsq

/-- (9x² - 1)f⁽ⁿ⁺²⁾ + (18n + 9)xf⁽ⁿ⁺¹⁾ + 9n²f⁽ⁿ⁾ が 0 < 3x < 1 で定数ならば，これを微分して
(9x² - 1)f⁽ⁿ⁺³⁾ + (18n + 27)xf⁽ⁿ⁺²⁾ + 9(n + 1)²f⁽ⁿ⁺¹⁾ = 0。 -/
theorem ode_succ {g h : ℝ → ℝ} (hgh : IsGH g h) (n : ℕ) (c : ℝ)
    (hc : ∀ y ∈ Ioo (0 : ℝ) (1 / 3), (9 * y ^ 2 - 1) * iteratedDeriv (n + 2) (f g h) y +
      (18 * n + 9) * y * iteratedDeriv (n + 1) (f g h) y +
        9 * n ^ 2 * iteratedDeriv n (f g h) y = c) :
    ∀ x ∈ Ioo (0 : ℝ) (1 / 3), (9 * x ^ 2 - 1) * iteratedDeriv (n + 3) (f g h) x +
      (18 * n + 27) * x * iteratedDeriv (n + 2) (f g h) x +
        9 * (n + 1) ^ 2 * iteratedDeriv (n + 1) (f g h) x = 0 := by
  intro x hx
  have hp : HasDerivAt (fun y : ℝ ↦ 9 * y ^ 2 - 1) (9 * (2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_mul 9).sub_const 1
  have hl : HasDerivAt (fun y : ℝ ↦ (18 * n + 9) * y) (18 * n + 9) x := by
    simpa using (hasDerivAt_id x).const_mul (18 * (n : ℝ) + 9)
  have h₁ := ((hp.mul (hasDerivAt_iteratedDeriv hgh (n + 2) hx)).add
    (hl.mul (hasDerivAt_iteratedDeriv hgh (n + 1) hx))).add
      ((hasDerivAt_iteratedDeriv hgh n hx).const_mul (9 * (n : ℝ) ^ 2))
  have h₂ : HasDerivAt (fun y ↦ (9 * y ^ 2 - 1) * iteratedDeriv (n + 2) (f g h) y +
      (18 * n + 9) * y * iteratedDeriv (n + 1) (f g h) y +
        9 * n ^ 2 * iteratedDeriv n (f g h) y) 0 x := by
    refine (hasDerivAt_const x c).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hc y hy
  have h₃ := h₁.unique h₂
  simp only [show n + 2 + 1 = n + 3 from rfl] at h₃
  linear_combination h₃

/-- n ≥ 1 のとき，0 < 3x < 1 で (9x² - 1)f⁽ⁿ⁺²⁾ + (18n + 9)xf⁽ⁿ⁺¹⁾ + 9n²f⁽ⁿ⁾ = 0
（n - 1 を n と書いて，(9x² - 1)f⁽ⁿ⁺³⁾ + (18n + 27)xf⁽ⁿ⁺²⁾ + 9(n + 1)²f⁽ⁿ⁺¹⁾ = 0）。 -/
theorem ode_iter {g h : ℝ → ℝ} (hgh : IsGH g h) (n : ℕ) :
    ∀ x ∈ Ioo (0 : ℝ) (1 / 3), (9 * x ^ 2 - 1) * iteratedDeriv (n + 3) (f g h) x +
      (18 * n + 27) * x * iteratedDeriv (n + 2) (f g h) x +
        9 * (n + 1) ^ 2 * iteratedDeriv (n + 1) (f g h) x = 0 := by
  induction n with
  | zero =>
    refine ode_succ hgh 0 18 fun y hy ↦ ?_
    have := ode hgh y hy
    simp only [Nat.cast_zero, zero_add]
    linear_combination this
  | succ n ih =>
    refine ode_succ hgh (n + 1) 0 fun y hy ↦ ?_
    have := ih y hy
    simp only [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl]
    push_cast
    linear_combination this

/-- 0 < 3x < 1 で (9x² - 1)u(x) = v(x)，v(x) → r（x → +0）ならば u(x) → -r。 -/
theorem tendsto_of_mul_eq {u v : ℝ → ℝ} {r : ℝ}
    (huv : ∀ y ∈ Ioo (0 : ℝ) (1 / 3), (9 * y ^ 2 - 1) * u y = v y)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 r)) : Tendsto u (𝓝[>] 0) (𝓝 (-r)) := by
  have hd : Tendsto (fun y : ℝ ↦ 9 * y ^ 2 - 1) (𝓝[>] 0) (𝓝 (9 * 0 ^ 2 - 1)) :=
    ((continuous_const.mul (continuous_pow 2)).sub continuous_const).tendsto 0
      |>.mono_left nhdsWithin_le_nhds
  have := hv.div hd (by norm_num)
  rw [show r / (9 * 0 ^ 2 - 1) = -r by ring] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with y hy
  have : 9 * y ^ 2 - 1 ≠ 0 := by linarith [one_sub_nine_mul_sq_pos hy]
  change v y / (9 * y ^ 2 - 1) = u y
  rw [← huv y hy]
  field_simp

/-- f'(x) = 3(h(x) - g(x))/√(1 - 9x²) → 3(π/2 - 0)/1 = 3π/2（x → +0）。 -/
theorem tendsto_iteratedDeriv_one {g h : ℝ → ℝ} (hgh : IsGH g h) :
    Tendsto (iteratedDeriv 1 (f g h)) (𝓝[>] 0) (𝓝 (3 * π / 2)) := by
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (1 / 3)] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 3) := ⟨le_rfl, by norm_num⟩
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have := (hgh.1 0 h0).tendsto.mono_left hle
    rwa [hgh.2.2.2.2.2.1] at this
  have hh : Tendsto h (𝓝[>] 0) (𝓝 (π / 2)) := by
    have := (hgh.2.1 0 h0).tendsto.mono_left hle
    rwa [hgh.2.2.2.2.2.2.1] at this
  have hs : Tendsto (fun y : ℝ ↦ √(1 - 9 * y ^ 2)) (𝓝[>] 0) (𝓝 √(1 - 9 * 0 ^ 2)) :=
    ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).sqrt).tendsto 0
      |>.mono_left nhdsWithin_le_nhds
  have := ((hh.sub hg).const_mul 3).div hs (by norm_num)
  rw [show 3 * (π / 2 - 0) / √(1 - 9 * 0 ^ 2) = 3 * π / 2 by norm_num; ring] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with y hy
  have hpos : 0 < √(1 - 9 * y ^ 2) := Real.sqrt_pos.2 (one_sub_nine_mul_sq_pos hy)
  change 3 * (h y - g y) / √(1 - 9 * y ^ 2) = iteratedDeriv 1 (f g h) y
  rw [iteratedDeriv_one, ← sqrt_mul_deriv_f hgh hy]
  field_simp

/-- (9x² - 1)f''(x) = 18 - 9xf'(x) → 18（x → +0）より f''(x) → -18。 -/
theorem tendsto_iteratedDeriv_two {g h : ℝ → ℝ} (hgh : IsGH g h) :
    Tendsto (iteratedDeriv 2 (f g h)) (𝓝[>] 0) (𝓝 (-18)) := by
  have hx : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have := tendsto_const_nhds (x := (18 : ℝ)) |>.sub
    ((tendsto_const_nhds (x := (9 : ℝ)) |>.mul hx).mul (tendsto_iteratedDeriv_one hgh))
  rw [show (18 : ℝ) - 9 * 0 * (3 * π / 2) = 18 by ring] at this
  refine tendsto_of_mul_eq (fun y hy ↦ ?_) this
  have := ode hgh y hy
  linear_combination this

/-- f⁽ⁿ⁺¹⁾，f⁽ⁿ⁺²⁾ が x → +0 で収束すれば，(9x² - 1)f⁽ⁿ⁺³⁾ = -(18n + 27)xf⁽ⁿ⁺²⁾ - 9(n + 1)²f⁽ⁿ⁺¹⁾
より f⁽ⁿ⁺³⁾ も収束する。 -/
theorem exists_tendsto_succ {g h : ℝ → ℝ} (hgh : IsGH g h) (n : ℕ) {L₁ L₂ : ℝ}
    (h₁ : Tendsto (iteratedDeriv (n + 1) (f g h)) (𝓝[>] 0) (𝓝 L₁))
    (h₂ : Tendsto (iteratedDeriv (n + 2) (f g h)) (𝓝[>] 0) (𝓝 L₂)) :
    ∃ L, Tendsto (iteratedDeriv (n + 3) (f g h)) (𝓝[>] 0) (𝓝 L) := by
  have hx : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have := ((tendsto_const_nhds (x := -(18 * (n : ℝ) + 27))).mul hx).mul h₂ |>.sub
    ((tendsto_const_nhds (x := 9 * ((n : ℝ) + 1) ^ 2)).mul h₁)
  refine ⟨_, tendsto_of_mul_eq (fun y hy ↦ ?_) this⟩
  have := ode_iter hgh n y hy
  linear_combination this

/-- g，h が条件を満たすとき，n ≥ 1 で極限 lim_{x→+0} f⁽ⁿ⁾(x) が存在する。 -/
theorem exists_isA {g h : ℝ → ℝ} (hgh : IsGH g h) : ∃ a, IsA g h a := by
  have key : ∀ n : ℕ, (∃ L, Tendsto (iteratedDeriv (n + 1) (f g h)) (𝓝[>] 0) (𝓝 L)) ∧
      (∃ L, Tendsto (iteratedDeriv (n + 2) (f g h)) (𝓝[>] 0) (𝓝 L)) := by
    intro n
    induction n with
    | zero => exact ⟨⟨_, tendsto_iteratedDeriv_one hgh⟩, ⟨_, tendsto_iteratedDeriv_two hgh⟩⟩
    | succ n ih =>
      obtain ⟨⟨L₁, h₁⟩, ⟨L₂, h₂⟩⟩ := ih
      exact ⟨⟨L₂, h₂⟩, exists_tendsto_succ hgh n h₁ h₂⟩
  have key' : ∀ n : ℕ, ∃ L, 1 ≤ n → Tendsto (iteratedDeriv n (f g h)) (𝓝[>] 0) (𝓝 L) := by
    rintro (_ | n)
    · exact ⟨0, fun h ↦ absurd h (by norm_num)⟩
    · obtain ⟨L, hL⟩ := (key n).1
      exact ⟨L, fun _ ↦ hL⟩
  choose a ha using key'
  exact ⟨a, ha⟩

/-- (1) 0 < 3x < 1 上で (9x² - 1)f⁽²⁾(x) + 9xf⁽¹⁾(x) = 18。 -/
theorem part1 {g h : ℝ → ℝ} (hgh : IsGH g h) :
    ∀ x ∈ Ioo (0 : ℝ) (1 / 3),
      (9 * x ^ 2 - 1) * iteratedDeriv 2 (f g h) x + 9 * x * iteratedDeriv 1 (f g h) x = 18 := by
  exact ode hgh

/-- (2) aₙ₊₂ = yₙaₙ を満たす yₙ は yₙ = 9n²。 -/
theorem part2 {g h : ℝ → ℝ} {a : ℕ → ℝ} (hgh : IsGH g h) (ha : IsA g h a) :
    ∀ n, 1 ≤ n → a (n + 2) = 9 * (n : ℝ) ^ 2 * a n := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hx : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd : Tendsto (fun y : ℝ ↦ 9 * y ^ 2 - 1) (𝓝[>] 0) (𝓝 (9 * 0 ^ 2 - 1)) :=
    ((continuous_const.mul (continuous_pow 2)).sub continuous_const).tendsto 0
      |>.mono_left nhdsWithin_le_nhds
  -- x → +0 として (9x² - 1)f⁽ᵐ⁺³⁾ + (18m + 27)xf⁽ᵐ⁺²⁾ + 9(m + 1)²f⁽ᵐ⁺¹⁾ = 0 の極限をとる
  have hlim := ((hd.mul (ha (m + 3) (by omega))).add
    (((tendsto_const_nhds (x := 18 * (m : ℝ) + 27)).mul hx).mul (ha (m + 2) (by omega)))).add
      ((tendsto_const_nhds (x := 9 * ((m : ℝ) + 1) ^ 2)).mul (ha (m + 1) (by omega)))
  have hzero : Tendsto (fun y ↦ (9 * y ^ 2 - 1) * iteratedDeriv (m + 3) (f g h) y +
      (18 * m + 27) * y * iteratedDeriv (m + 2) (f g h) y +
        9 * (m + 1) ^ 2 * iteratedDeriv (m + 1) (f g h) y) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with y hy
    exact (ode_iter hgh m y hy).symm
  have := tendsto_nhds_unique hlim hzero
  simp only [show m + 1 + 2 = m + 3 from rfl]
  push_cast
  linear_combination -this

namespace Alt.Leibniz

/-- (9x² - 1)' = 18x。 -/
theorem deriv_quad : deriv (fun y : ℝ ↦ 9 * y ^ 2 - 1) = fun y ↦ 18 * y := by
  funext y
  have : HasDerivAt (fun y : ℝ ↦ 9 * y ^ 2 - 1) (18 * y) y := by
    convert ((hasDerivAt_pow 2 y).const_mul 9).sub_const 1 using 1
    ring
  exact this.deriv

/-- (cx)' = c。 -/
theorem deriv_lin (c : ℝ) : deriv (fun y : ℝ ↦ c * y) = fun _ ↦ c := by
  funext y
  exact (by simpa using (hasDerivAt_id y).const_mul c :
    HasDerivAt (fun y : ℝ ↦ c * y) c y).deriv

/-- 9x² - 1 の 3 階以上の導関数は 0。 -/
theorem iteratedDeriv_quad_add_three (i : ℕ) (x : ℝ) :
    iteratedDeriv (i + 3) (fun y : ℝ ↦ 9 * y ^ 2 - 1) x = 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', deriv_quad, deriv_lin,
    deriv_const', iteratedDeriv_const]
  split_ifs <;> rfl

/-- (9x² - 1)'' = 18。 -/
theorem iteratedDeriv_quad_two (x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ 9 * y ^ 2 - 1) x = 18 := by
  rw [iteratedDeriv_succ', iteratedDeriv_one, deriv_quad, deriv_lin]

/-- 9x の 2 階以上の導関数は 0。 -/
theorem iteratedDeriv_lin_add_two (i : ℕ) (x : ℝ) :
    iteratedDeriv (i + 2) (fun y : ℝ ↦ 9 * y) x = 0 := by
  rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_lin, deriv_const', iteratedDeriv_const]
  split_ifs <;> rfl

/-- f は 0 < 3x < 1 で何回でも微分可能なので，各 f⁽ᵏ⁾ もそこで何回でも微分可能。 -/
theorem contDiffAt_iteratedDeriv {g h : ℝ → ℝ} (hgh : IsGH g h) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) : ContDiffAt ℝ ∞ (iteratedDeriv k (f g h)) x := by
  induction k with
  | zero =>
    exact (hgh.2.2.1.mul hgh.2.2.2.1).contDiffAt (isOpen_Ioo.mem_nhds hx)
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

/-- f⁽ᵏ⁾ の n 階導関数は f⁽ⁿ⁺ᵏ⁾。 -/
theorem iteratedDeriv_iteratedDeriv (n k : ℕ) (u : ℝ → ℝ) :
    iteratedDeriv n (iteratedDeriv k u) = iteratedDeriv (n + k) u := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]

/-- ライプニッツの公式：{(9x² - 1)f''}⁽ⁿ⁾ = (9x² - 1)f⁽ⁿ⁺²⁾ + 18nxf⁽ⁿ⁺¹⁾ + 9n(n - 1)f⁽ⁿ⁾
（9x² - 1 の 3 階以上の導関数は 0）。 -/
theorem iteratedDeriv_quad_mul {g h : ℝ → ℝ} (hgh : IsGH g h) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) :
    iteratedDeriv n (fun y ↦ (9 * y ^ 2 - 1) * iteratedDeriv 2 (f g h) y) x =
      (9 * x ^ 2 - 1) * iteratedDeriv (n + 2) (f g h) x +
        18 * n * x * iteratedDeriv (n + 1) (f g h) x +
          9 * n * (n - 1) * iteratedDeriv n (f g h) x := by
  have hp : ContDiffAt ℝ n (fun y : ℝ ↦ 9 * y ^ 2 - 1) x := by fun_prop
  have hu := (contDiffAt_iteratedDeriv hgh 2 hx).of_le (m := n) (by exact_mod_cast le_top)
  rw [iteratedDeriv_fun_mul hp hu]
  rcases n with _ | _ | m
  · simp
  · simp only [zero_add, Nat.reduceAdd, iteratedDeriv_iteratedDeriv, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton, Nat.choose_succ_self_right, Nat.cast_one,
      iteratedDeriv_zero, one_mul, tsub_zero, Nat.choose_self, iteratedDeriv_one,
      deriv_sub_const_fun, differentiableAt_const, differentiableAt_fun_id,
      DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul, deriv_fun_pow,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, tsub_self, sub_self,
      mul_zero, add_zero, add_right_inj, mul_eq_mul_right_iff]
    left
    ring
  · simp [Finset.sum_range_succ', iteratedDeriv_quad_add_three, iteratedDeriv_iteratedDeriv,
      iteratedDeriv_quad_two, Nat.cast_choose_two]
    ring

/-- ライプニッツの公式：(9xf')⁽ⁿ⁾ = 9xf⁽ⁿ⁺¹⁾ + 9nf⁽ⁿ⁾（9x の 2 階以上の導関数は 0）。 -/
theorem iteratedDeriv_lin_mul {g h : ℝ → ℝ} (hgh : IsGH g h) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) (1 / 3)) :
    iteratedDeriv n (fun y ↦ 9 * y * iteratedDeriv 1 (f g h) y) x =
      9 * x * iteratedDeriv (n + 1) (f g h) x + 9 * n * iteratedDeriv n (f g h) x := by
  have hp : ContDiffAt ℝ n (fun y : ℝ ↦ 9 * y) x := by fun_prop
  have hu := (contDiffAt_iteratedDeriv hgh 1 hx).of_le (m := n) (by exact_mod_cast le_top)
  rw [iteratedDeriv_fun_mul hp hu]
  simp only [iteratedDeriv_iteratedDeriv]
  rcases n with _ | m
  · simp
  · simp [Finset.sum_range_succ', iteratedDeriv_lin_add_two]
    ring

/-- (1) の等式 (9x² - 1)f'' + 9xf' = 18 の両辺を n 回（n ≥ 1）微分すると，ライプニッツの公式より
(9x² - 1)f⁽ⁿ⁺²⁾ + (18n + 9)xf⁽ⁿ⁺¹⁾ + 9n²f⁽ⁿ⁾ = 0。 -/
theorem ode_leibniz {g h : ℝ → ℝ} (hgh : IsGH g h) {n : ℕ} (hn : 1 ≤ n) :
    ∀ x ∈ Ioo (0 : ℝ) (1 / 3), (9 * x ^ 2 - 1) * iteratedDeriv (n + 2) (f g h) x +
      (18 * n + 9) * x * iteratedDeriv (n + 1) (f g h) x +
        9 * n ^ 2 * iteratedDeriv n (f g h) x = 0 := by
  intro x hx
  have hF : (fun y ↦ (9 * y ^ 2 - 1) * iteratedDeriv 2 (f g h) y +
      9 * y * iteratedDeriv 1 (f g h) y) =ᶠ[𝓝 x] fun _ ↦ (18 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ode hgh y hy
  have h₁ : ContDiffAt ℝ n (fun y ↦ (9 * y ^ 2 - 1) * iteratedDeriv 2 (f g h) y) x :=
    (by fun_prop : ContDiffAt ℝ n (fun y : ℝ ↦ 9 * y ^ 2 - 1) x).mul
      ((contDiffAt_iteratedDeriv hgh 2 hx).of_le (by exact_mod_cast le_top))
  have h₂ : ContDiffAt ℝ n (fun y ↦ 9 * y * iteratedDeriv 1 (f g h) y) x :=
    (by fun_prop : ContDiffAt ℝ n (fun y : ℝ ↦ 9 * y) x).mul
      ((contDiffAt_iteratedDeriv hgh 1 hx).of_le (by exact_mod_cast le_top))
  have := hF.iteratedDeriv_eq n
  rw [iteratedDeriv_fun_add h₁ h₂, iteratedDeriv_quad_mul hgh n hx, iteratedDeriv_lin_mul hgh n hx,
    iteratedDeriv_const] at this
  simp only [Nat.one_le_iff_ne_zero.1 hn, ↓reduceIte] at this
  linear_combination this

/-- (2) 別解（ライプニッツの公式）：aₙ₊₂ = yₙaₙ を満たす yₙ は yₙ = 9n²。 -/
theorem part2 {g h : ℝ → ℝ} {a : ℕ → ℝ} (hgh : IsGH g h) (ha : IsA g h a) :
    ∀ n, 1 ≤ n → a (n + 2) = 9 * (n : ℝ) ^ 2 * a n := by
  intro n hn
  have hx : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd : Tendsto (fun y : ℝ ↦ 9 * y ^ 2 - 1) (𝓝[>] 0) (𝓝 (9 * 0 ^ 2 - 1)) :=
    ((continuous_const.mul (continuous_pow 2)).sub continuous_const).tendsto 0
      |>.mono_left nhdsWithin_le_nhds
  -- x → +0 として (9x² - 1)f⁽ⁿ⁺²⁾ + (18n + 9)xf⁽ⁿ⁺¹⁾ + 9n²f⁽ⁿ⁾ = 0 の極限をとる
  have hlim := ((hd.mul (ha (n + 2) (by omega))).add
    (((tendsto_const_nhds (x := 18 * (n : ℝ) + 9)).mul hx).mul (ha (n + 1) (by omega)))).add
      ((tendsto_const_nhds (x := 9 * (n : ℝ) ^ 2)).mul (ha n hn))
  have hzero : Tendsto (fun y ↦ (9 * y ^ 2 - 1) * iteratedDeriv (n + 2) (f g h) y +
      (18 * n + 9) * y * iteratedDeriv (n + 1) (f g h) y +
        9 * n ^ 2 * iteratedDeriv n (f g h) y) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with y hy
    exact (ode_leibniz hgh hn y hy).symm
  have := tendsto_nhds_unique hlim hzero
  linear_combination -this

end Alt.Leibniz

end NyushiMath.Kyushu.Y2025.LateScience.Problem02
