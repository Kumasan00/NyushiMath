module

public import Mathlib
import NyushiMath.Lib.ArcLength

/-!
# 神戸大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem05

open Set

/-- f の条件：x ≥ 0 で連続，x ≥ 0 で f(x) ≥ 0，x > 0 で微分可能，導関数 f'(x) は（x > 0 で）連続。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ici 0) ∧ (∀ x ≥ 0, 0 ≤ f x) ∧ DifferentiableOn ℝ f (Ioi 0) ∧
    ContinuousOn (deriv f) (Ioi 0)

/-- g(t)：原点 O と点 P(t, f(t)) の距離。 -/
noncomputable def g (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[t, f t]

/-- h(t)：曲線 y = f(x)（1 ≤ x ≤ t）の長さ。曲線 x ↦ (x, f(x)) の全変動（内接する折れ線の
長さの上限）で，t = 1 では 0。 -/
noncomputable def h (f : ℝ → ℝ) (t : ℝ) : ENNReal :=
  eVariationOn (fun x ↦ (!₂[x, f x] : EuclideanSpace ℝ (Fin 2))) (Icc 1 t)

/-- x > 0 のとき，(f(x)/x)' = -(f(x) - x f'(x))/x²。 -/
theorem hasDerivAt_div_self {f : ℝ → ℝ} (hf : IsF f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ f y / y) (-(f x - x * deriv f x) / x ^ 2) x := by
  have hd : HasDerivAt f (deriv f x) x :=
    (hf.2.2.1.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  convert hd.div (hasDerivAt_id' x) hx.ne' using 1
  ring

/-- (1) t > 1 とし，開区間 (1, t) で常に f(x) - x f'(x) = 0 ならば，閉区間 [1, t] で
f(x)/x は定数である。 -/
theorem part1 {f : ℝ → ℝ} (hf : IsF f) {t : ℝ} (_ht : 1 < t)
    (h0 : ∀ x ∈ Ioo 1 t, f x - x * deriv f x = 0) :
    ∃ c, ∀ x ∈ Icc 1 t, f x / x = c := by
  refine ⟨f 1 / 1, fun x hx ↦ ?_⟩
  rcases hx.1.eq_or_lt with rfl | h1x
  · rfl
  -- f(x)/x は x > 0 で連続で，(1, x) で導関数が 0 なので，平均値の定理より f(x)/x = f(1)/1
  have hcont : ContinuousOn (fun y ↦ f y / y) (Icc 1 x) :=
    (hf.1.mono fun y (hy : y ∈ Icc 1 x) ↦ le_trans zero_le_one hy.1).div continuousOn_id
      fun y hy ↦ (lt_of_lt_of_le one_pos hy.1).ne'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y ↦ f y / y) _ h1x hcont
    fun y hy ↦ hasDerivAt_div_self hf (lt_trans one_pos hy.1)
  rw [h0 c ⟨hc.1, lt_of_lt_of_le hc.2 hx.2⟩, neg_zero, zero_div, eq_comm,
    div_eq_zero_iff, sub_eq_zero] at hslope
  exact hslope.resolve_right (sub_ne_zero.2 h1x.ne')

/-- g(t) = √(t² + f(t)²)。 -/
theorem g_eq (f : ℝ → ℝ) (t : ℝ) : g f t = √(t ^ 2 + f t ^ 2) := by
  rw [g, EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two]

/-- (2) の仮定を満たす f が存在する（例：f(x) = √3 x）。 -/
theorem exists_isF : ∃ f, IsF f ∧ ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2 := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ √3 * x) (√3) x := by
    simpa using (hasDerivAt_id x).const_mul √3
  have hderiv : deriv (fun x ↦ √3 * x) = fun _ ↦ √3 := funext fun x ↦ (hd x).deriv
  refine ⟨fun x ↦ √3 * x, ⟨by fun_prop, fun x hx ↦ by positivity,
    fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt,
    by rw [hderiv]; exact continuousOn_const⟩, fun t ht ↦ ?_⟩
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- g(t) = √(t² + 3t²) = 2t
  have hg : g (fun x ↦ √3 * x) t = 2 * t := by
    rw [g_eq, mul_pow, h3, show t ^ 2 + 3 * t ^ 2 = (2 * t) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  -- h(t) = ∫_1^t √(1 + 3) dx = 2(t - 1)
  have hh : h (fun x ↦ √3 * x) t = ENNReal.ofReal (2 * (t - 1)) := by
    rw [h, NyushiMath.eVariationOn_graph_eq_integral_sqrt (f' := fun _ ↦ √3) ht
      (fun x _ ↦ hd x) continuousOn_const, h3,
      show √(1 + 3 : ℝ) = 2 by rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num]; simp]
    simp [mul_comm]
  rw [hg, hh, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  ring_nf

/-- t ≥ 1 のとき，曲線 y = f(x)（1 ≤ x ≤ t）の長さは h(t) = ∫_1^t √(1 + f'(x)²) dx。 -/
theorem h_eq {f : ℝ → ℝ} (hf : IsF f) {t : ℝ} (ht : 1 ≤ t) :
    h f t = ENNReal.ofReal (∫ x in 1..t, √(1 + deriv f x ^ 2)) := by
  have hsub : Icc 1 t ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le one_pos hx.1
  exact NyushiMath.eVariationOn_graph_eq_integral_sqrt ht
    (fun x hx ↦ (hf.2.2.1.differentiableAt (Ioi_mem_nhds (hsub hx))).hasDerivAt)
    (hf.2.2.2.mono hsub)

/-- (2) の仮定のもとで，t ≥ 1 のとき √(t² + f(t)²) = ∫_1^t √(1 + f'(x)²) dx + 2。 -/
theorem sqrt_eq_integral_add_two {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) {t : ℝ} (ht : 1 ≤ t) :
    √(t ^ 2 + f t ^ 2) = (∫ x in 1..t, √(1 + deriv f x ^ 2)) + 2 := by
  have hI : 0 ≤ ∫ x in 1..t, √(1 + deriv f x ^ 2) :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ Real.sqrt_nonneg _
  have := hgh t ht
  rw [h_eq hf ht, g_eq, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add hI (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) (by linarith)] at this
  exact this

/-- (2) の仮定のもとで，t = 1 とすると √(1 + f(1)²) = 2 で，f(1) ≥ 0 より f(1) = √3。 -/
theorem f_one {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) : f 1 = √3 := by
  have h1 := sqrt_eq_integral_add_two hf hgh le_rfl
  rw [intervalIntegral.integral_same, zero_add, one_pow] at h1
  have hsq : 1 + f 1 ^ 2 = 2 ^ 2 := by
    rw [← h1, Real.sq_sqrt (by positivity)]
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (hf.2.1 1 zero_le_one)]
  linarith

/-- (2) の仮定のもとで，両辺を t で微分すると，t > 1 のとき
t + f(t) f'(t) = √(1 + f'(t)²) √(t² + f(t)²)。 -/
theorem add_mul_deriv_eq {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) {t : ℝ} (ht : 1 < t) :
    t + f t * deriv f t = √(1 + deriv f t ^ 2) * √(t ^ 2 + f t ^ 2) := by
  have ht0 : 0 < t := lt_trans one_pos ht
  have hd : HasDerivAt f (deriv f t) t :=
    (hf.2.2.1.differentiableAt (Ioi_mem_nhds ht0)).hasDerivAt
  have hpos : 0 < t ^ 2 + f t ^ 2 := by positivity
  -- 左辺の導関数
  have hL : HasDerivAt (fun s ↦ √(s ^ 2 + f s ^ 2))
      ((2 * t + 2 * f t * deriv f t) / (2 * √(t ^ 2 + f t ^ 2))) t := by
    have := ((hasDerivAt_pow 2 t).add (hd.pow 2)).sqrt hpos.ne'
    convert this using 2
    push_cast
    ring
  -- 右辺の導関数
  have hcont : ContinuousOn (fun x ↦ √(1 + deriv f x ^ 2)) (Ioi 0) :=
    ((continuousOn_const.add (hf.2.2.2.pow 2))).sqrt
  have hR : HasDerivAt (fun s ↦ (∫ x in 1..s, √(1 + deriv f x ^ 2)) + 2)
      (√(1 + deriv f t ^ 2)) t := by
    refine (intervalIntegral.integral_hasDerivAt_right ?_
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi t ht0)
      (hcont.continuousAt (Ioi_mem_nhds ht0))).add_const 2
    refine (hcont.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact fun x hx ↦ lt_of_lt_of_le one_pos hx.1
  have hR' : HasDerivAt (fun s ↦ √(s ^ 2 + f s ^ 2)) (√(1 + deriv f t ^ 2)) t :=
    hR.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht)
      fun s hs ↦ sqrt_eq_integral_add_two hf hgh (le_of_lt hs))
  have he := hL.unique hR'
  have hs : 0 < √(t ^ 2 + f t ^ 2) := Real.sqrt_pos.2 hpos
  rw [div_eq_iff (by positivity)] at he
  linarith

/-- (2) の仮定のもとで，t > 1 のとき f(t) - t f'(t) = 0
（前の式の両辺を2乗すると (f(t) - t f'(t))² = 0）。 -/
theorem sub_mul_deriv_eq_zero {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) {t : ℝ} (ht : 1 < t) :
    f t - t * deriv f t = 0 := by
  have he := add_mul_deriv_eq hf hgh ht
  have hsq : (t + f t * deriv f t) ^ 2 = (1 + deriv f t ^ 2) * (t ^ 2 + f t ^ 2) := by
    rw [he, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have : (f t - t * deriv f t) ^ 2 = 0 := by linear_combination -hsq
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- (2) t ≥ 1 を満たす任意の t で g(t) = h(t) + 2 ならば，f(1) = √3 で，t ≥ 1 のとき
f(t) = √3 t。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) :
    f 1 = √3 ∧ ∀ t ≥ 1, f t = √3 * t := by
  have h1 := f_one hf hgh
  refine ⟨h1, fun t ht ↦ ?_⟩
  -- (1) より [1, t + 1] で f(x)/x は定数で，その値は f(1)/1 = √3
  obtain ⟨c, hc⟩ := part1 hf (by linarith : (1 : ℝ) < t + 1)
    fun x hx ↦ sub_mul_deriv_eq_zero hf hgh hx.1
  have hc1 := hc 1 ⟨le_rfl, by linarith⟩
  have hct := hc t ⟨ht, by linarith⟩
  rw [h1, div_one] at hc1
  rw [← hc1, div_eq_iff (by linarith)] at hct
  exact hct

namespace Alt.TriangleInequality

/-- 点 P(t, f(t))。 -/
local notation "P" f:max t:max => (!₂[t, f t] : EuclideanSpace ℝ (Fin 2))

/-- (2) の仮定のもとで，t ≥ 1 のとき OP(1) + P(1)P(t) ≤ OP(t)：弦 P(1)P(t) の長さは
曲線の長さ h(t) 以下で，OP(t) = h(t) + 2 = h(t) + OP(1)。 -/
theorem dist_add_dist_le {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) {t : ℝ} (ht : 1 ≤ t) :
    dist 0 (P f 1) + dist (P f 1) (P f t) ≤ dist 0 (P f t) := by
  -- OP(1) = √(1 + f(1)²) = 2
  have h1 : dist (0 : EuclideanSpace ℝ (Fin 2)) (P f 1) = 2 := by
    change g f 1 = 2
    rw [g_eq, f_one hf hgh, Real.sq_sqrt (by norm_num),
      show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- 弦の長さは曲線の長さ以下
  have hchord : ENNReal.ofReal (dist (P f 1) (P f t)) ≤ h f t := by
    rw [← edist_dist, h]
    exact eVariationOn.edist_le (fun x ↦ (!₂[x, f x] : EuclideanSpace ℝ (Fin 2)))
      (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  have hle : ENNReal.ofReal (dist (P f 1) (P f t) + 2) ≤ ENNReal.ofReal (g f t) := by
    rw [hgh t ht, ENNReal.ofReal_add dist_nonneg (by norm_num), ENNReal.ofReal_ofNat]
    exact add_le_add_left hchord 2
  rw [ENNReal.ofReal_le_ofReal_iff (by rw [g]; exact dist_nonneg)] at hle
  rw [h1]
  change _ ≤ g f t
  linarith

/-- (2) の仮定のもとで，t ≥ 1 のとき P(1) は線分 OP(t) 上にある
（三角不等式の等号成立条件）。 -/
theorem wbtw {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) {t : ℝ} (ht : 1 ≤ t) :
    Wbtw ℝ 0 (P f 1) (P f t) :=
  dist_add_dist_eq_iff.1 ((dist_add_dist_le hf hgh ht).antisymm (dist_triangle _ _ _))

/-- (2) 別解（三角不等式）：t ≥ 1 を満たす任意の t で g(t) = h(t) + 2 ならば，f(1) = √3 で，
t ≥ 1 のとき f(t) = √3 t。 -/
theorem part2 {f : ℝ → ℝ} (hf : IsF f)
    (hgh : ∀ t ≥ 1, ENNReal.ofReal (g f t) = h f t + 2) :
    f 1 = √3 ∧ ∀ t ≥ 1, f t = √3 * t := by
  have h1 := f_one hf hgh
  refine ⟨h1, fun t ht ↦ ?_⟩
  -- P(1) = r P(t)（0 ≤ r ≤ 1）と書けて，1 = r t，√3 = r f(t)
  obtain ⟨r, -, hr⟩ := wbtw hf hgh ht
  rw [AffineMap.lineMap_apply_module] at hr
  have hx := congrArg (· 0) hr
  have hy := congrArg (· 1) hr
  simp only [smul_zero, zero_add, PiLp.smul_apply, smul_eq_mul] at hx hy
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  rw [h1] at hy
  -- r t = 1 より f(t) = √3 / r = √3 t
  have : r * (f t - √3 * t) = 0 := by linear_combination hy - √3 * hx
  have hr0 : r ≠ 0 := by rintro rfl; simp at hx
  linarith [(mul_eq_zero.1 this).resolve_left hr0]

end Alt.TriangleInequality

end NyushiMath.Kobe.Y2025.Science.Problem05
