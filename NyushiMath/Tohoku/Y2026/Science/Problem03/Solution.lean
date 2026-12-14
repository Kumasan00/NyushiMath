module

public import Mathlib

/-!
# 東北大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem03

open Real

open Filter Set Topology

/-- 実数全体を定義域とする関数 f(x)：|x| ≤ 1 のとき 8x³ - 6x² + 2，|x| > 1 のとき
3x⁴ + ax³ + bx² + cx + d。 -/
noncomputable def f (a b c d : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 8 * x ^ 3 - 6 * x ^ 2 + 2 else 3 * x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d

/-- (2) の対象：f(x) の最小値を与える x。 -/
def IsMinimizer (a b c d x : ℝ) : Prop := IsLeast (Set.range (f a b c d)) (f a b c d x)

/-- 内側の式 8x³ - 6x² + 2 の導関数は 24x² - 12x。 -/
theorem hasDerivAt_inner (x : ℝ) :
    HasDerivAt (fun x ↦ 8 * x ^ 3 - 6 * x ^ 2 + 2) (24 * x ^ 2 - 12 * x) x := by
  have := (((hasDerivAt_pow 3 x).const_mul 8).sub ((hasDerivAt_pow 2 x).const_mul 6)).add_const 2
  convert this using 1
  push_cast
  ring

/-- 外側の式 3x⁴ + ax³ + bx² + cx + d の導関数は 12x³ + 3ax² + 2bx + c。 -/
theorem hasDerivAt_outer (a b c d x : ℝ) :
    HasDerivAt (fun x ↦ 3 * x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d)
      (12 * x ^ 3 + 3 * a * x ^ 2 + 2 * b * x + c) x := by
  have := (((((hasDerivAt_pow 4 x).const_mul 3).add ((hasDerivAt_pow 3 x).const_mul a)).add
    ((hasDerivAt_pow 2 x).const_mul b)).add ((hasDerivAt_id x).const_mul c)).add_const d
  convert this using 1
  · funext y
    simp only [Pi.add_apply, id]
  · push_cast
    ring

/-- |x| ≤ 1 では f(x) = 8x³ - 6x² + 2。 -/
theorem f_of_abs_le {a b c d x : ℝ} (hx : |x| ≤ 1) :
    f a b c d x = 8 * x ^ 3 - 6 * x ^ 2 + 2 := by
  simp [f, hx]

/-- |x| > 1 では f(x) = 3x⁴ + ax³ + bx² + cx + d。 -/
theorem f_of_one_lt_abs {a b c d x : ℝ} (hx : 1 < |x|) :
    f a b c d x = 3 * x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d := by
  simp [f, hx.not_ge]

/-- x₀ で微分可能な関数 f が，x₀ の片側 s（(x₀, ∞) または (-∞, x₀)）で微分可能な関数 u に
一致するならば，u(x₀) = f(x₀)（つなぎ目で連続）かつ u'(x₀) = f'(x₀)。 -/
theorem eq_of_eventuallyEq {f u : ℝ → ℝ} {u' x₀ : ℝ} {s : Set ℝ} [(𝓝[s] x₀).NeBot]
    (hs : UniqueDiffWithinAt ℝ s x₀) (hf : DifferentiableAt ℝ f x₀) (hu : HasDerivAt u u' x₀)
    (h : f =ᶠ[𝓝[s] x₀] u) : u x₀ = f x₀ ∧ u' = deriv f x₀ := by
  have hval : u x₀ = f x₀ :=
    tendsto_nhds_unique (hu.continuousAt.continuousWithinAt.tendsto.congr' h.symm)
      hf.continuousAt.continuousWithinAt.tendsto
  exact ⟨hval, hs.eq_deriv _ (hu.hasDerivWithinAt.congr_of_eventuallyEq h hval.symm)
    hf.hasDerivAt.hasDerivWithinAt⟩

/-- 逆に，f が x₀ の左側（x₀ を含む）で u，右側（x₀ を含む）で v に一致し，u'(x₀) = v'(x₀) ならば，
f は x₀ で微分可能。 -/
theorem hasDerivAt_of_eventuallyEq {f u v : ℝ → ℝ} {f' x₀ : ℝ} (hu : HasDerivAt u f' x₀)
    (hv : HasDerivAt v f' x₀) (hl : f =ᶠ[𝓝[≤] x₀] u) (hr : f =ᶠ[𝓝[≥] x₀] v)
    (hux : f x₀ = u x₀) (hvx : f x₀ = v x₀) : HasDerivAt f f' x₀ := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
  exact (hu.hasDerivWithinAt.congr_of_eventuallyEq hl hux).union
    (hv.hasDerivWithinAt.congr_of_eventuallyEq hr hvx)

/-- f が x = ±1 で微分可能ならば，つなぎ目で外側の式 g(x) = 3x⁴ + ax³ + bx² + cx + d と
内側の式 p(x) = 8x³ - 6x² + 2 の値と微分係数が一致する：g(1) = p(1) = 4，g'(1) = p'(1) = 12，
g(-1) = p(-1) = -12，g'(-1) = p'(-1) = 36。 -/
theorem glue {a b c d : ℝ} (hd : Differentiable ℝ (f a b c d)) :
    3 + a + b + c + d = 4 ∧ 12 + 3 * a + 2 * b + c = 12 ∧
      3 - a + b - c + d = -12 ∧ -12 + 3 * a - 2 * b + c = 36 := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hf₁ : f a b c d 1 = 4 := by norm_num [f]
  have hf₂ : f a b c d (-1) = -12 := by norm_num [f]
  -- x = 1 の左側では内側の式，右側では外側の式
  obtain ⟨h₁, h₁'⟩ := eq_of_eventuallyEq (uniqueDiffWithinAt_Iio 1) (hd 1) (hasDerivAt_inner 1)
    (f := f a b c d) (by
      filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
      exact f_of_abs_le (abs_le.2 ⟨hx.1.le, hx.2.le⟩))
  obtain ⟨h₂, h₂'⟩ := eq_of_eventuallyEq (uniqueDiffWithinAt_Ioi 1) (hd 1)
    (hasDerivAt_outer a b c d 1) (f := f a b c d) (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      exact f_of_one_lt_abs (hx.trans_le (le_abs_self x)))
  -- x = -1 の左側では外側の式，右側では内側の式
  obtain ⟨h₃, h₃'⟩ := eq_of_eventuallyEq (uniqueDiffWithinAt_Iio (-1)) (hd (-1))
    (hasDerivAt_outer a b c d (-1)) (f := f a b c d) (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < -1)
      exact f_of_one_lt_abs (by linarith [neg_le_abs x]))
  obtain ⟨h₄, h₄'⟩ := eq_of_eventuallyEq (uniqueDiffWithinAt_Ioi (-1)) (hd (-1))
    (hasDerivAt_inner (-1)) (f := f a b c d) (by
      filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
      exact f_of_abs_le (abs_le.2 ⟨hx.1.le, hx.2.le⟩))
  rw [hf₁] at h₁ h₂
  rw [hf₂] at h₃ h₄
  norm_num at h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- つなぎ目 x = ±1 での値と微分係数の一致の4条件を解くと a = 8，b = -12，c = 0，d = 5。 -/
theorem coeffs_of_glue {a b c d : ℝ} (h₁ : 3 + a + b + c + d = 4)
    (h₂ : 12 + 3 * a + 2 * b + c = 12) (h₃ : 3 - a + b - c + d = -12)
    (h₄ : -12 + 3 * a - 2 * b + c = 36) : a = 8 ∧ b = -12 ∧ c = 0 ∧ d = 5 := by
  have hb : b = -12 := by linarith
  have ha : a = 8 := by linarith
  refine ⟨ha, hb, by linarith, by linarith⟩

/-- (1) f がすべての x で微分可能であるのは，a = 8，b = -12，c = 0，d = 5 のときに限る。 -/
theorem part1 (a b c d : ℝ) :
    Differentiable ℝ (f a b c d) ↔ a = 8 ∧ b = -12 ∧ c = 0 ∧ d = 5 := by
  constructor
  · intro hd
    obtain ⟨h₁, h₂, h₃, h₄⟩ := glue hd
    exact coeffs_of_glue h₁ h₂ h₃ h₄
  · rintro ⟨rfl, rfl, rfl, rfl⟩ x
    rcases lt_trichotomy |x| 1 with hx | hx | hx
    · -- |x| < 1 の近くでは内側の式
      refine (hasDerivAt_inner x).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
      exact f_of_abs_le (le_of_lt hy)
    · -- つなぎ目 x = ±1：両側の式の値と微分係数が一致する
      have hlt : (-1 : ℝ) < 1 := by norm_num
      rcases (abs_eq zero_le_one).1 hx with rfl | rfl
      · refine (hasDerivAt_of_eventuallyEq (hasDerivAt_inner 1)
          ((hasDerivAt_outer 8 (-12) 0 5 1).congr_deriv (by norm_num)) ?_ ?_
          (f_of_abs_le (by norm_num)) (by norm_num [f])).differentiableAt
        · filter_upwards [Ioc_mem_nhdsLE hlt] with y hy
          exact f_of_abs_le (abs_le.2 ⟨hy.1.le, hy.2⟩)
        · filter_upwards [self_mem_nhdsWithin] with y (hy : 1 ≤ y)
          rcases hy.lt_or_eq with hy | rfl
          · exact f_of_one_lt_abs (hy.trans_le (le_abs_self y))
          · norm_num [f]
      · refine (hasDerivAt_of_eventuallyEq (f' := 36)
          ((hasDerivAt_outer 8 (-12) 0 5 (-1)).congr_deriv (by norm_num))
          ((hasDerivAt_inner (-1)).congr_deriv (by norm_num)) ?_ ?_
          (by norm_num [f]) (f_of_abs_le (by norm_num))).differentiableAt
        · filter_upwards [self_mem_nhdsWithin] with y (hy : y ≤ -1)
          rcases hy.lt_or_eq with hy | rfl
          · exact f_of_one_lt_abs (by linarith [neg_le_abs y])
          · norm_num [f]
        · filter_upwards [Ico_mem_nhdsGE hlt] with y hy
          exact f_of_abs_le (abs_le.2 ⟨hy.1, hy.2.le⟩)
    · -- |x| > 1 の近くでは外側の式
      refine (hasDerivAt_outer 8 (-12) 0 5 x).differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact f_of_one_lt_abs hy

/-- -1 ≤ x ≤ 0 で 8x³ - 6x² + 2 は増加（f'(x) = 12x(2x - 1) ≥ 0）。 -/
theorem inner_monotoneOn_Icc_neg_one_zero :
    MonotoneOn (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x ^ 2 + 2) (Icc (-1) 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_inner x).deriv]
  nlinarith [hx.1, hx.2]

/-- 0 ≤ x ≤ 1/2 で 8x³ - 6x² + 2 は減少（f'(x) = 12x(2x - 1) ≤ 0）。 -/
theorem inner_antitoneOn_Icc_zero_half :
    AntitoneOn (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x ^ 2 + 2) (Icc 0 (1 / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_inner x).deriv]
  nlinarith [hx.1, hx.2]

/-- 1/2 ≤ x ≤ 1 で 8x³ - 6x² + 2 は増加（f'(x) = 12x(2x - 1) ≥ 0）。 -/
theorem inner_monotoneOn_Icc_half_one :
    MonotoneOn (fun x : ℝ ↦ 8 * x ^ 3 - 6 * x ^ 2 + 2) (Icc (1 / 2) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_inner x).deriv]
  nlinarith [hx.1, hx.2]

/-- 増減表より，-1 ≤ x ≤ 1 で 8x³ - 6x² + 2 ≥ -12（最小値は端点の値 f(-1) = -12）。 -/
theorem inner_ge {x : ℝ} (hx : x ∈ Icc (-1) 1) : -12 ≤ 8 * x ^ 3 - 6 * x ^ 2 + 2 := by
  rcases le_total x 0 with h₀ | h₀
  · have := inner_monotoneOn_Icc_neg_one_zero ⟨le_refl _, by norm_num⟩ ⟨hx.1, h₀⟩
      (show (-1 : ℝ) ≤ x from hx.1)
    norm_num at this
    linarith
  rcases le_total x (1 / 2) with h₁ | h₁
  · have := inner_antitoneOn_Icc_zero_half ⟨h₀, h₁⟩ ⟨by norm_num, le_refl _⟩ h₁
    norm_num at this
    linarith
  · have := inner_monotoneOn_Icc_half_one ⟨le_refl _, by norm_num⟩ ⟨h₁, hx.2⟩ h₁
    norm_num at this
    linarith

/-- x ≥ 1 で 3x⁴ + 8x³ - 12x² + 5 は増加（f'(x) = 12x(x² + 2x - 2) で x² + 2x - 2 ≥ 1 > 0）。 -/
theorem outer_monotoneOn_Ici :
    MonotoneOn (fun x : ℝ ↦ 3 * x ^ 4 + 8 * x ^ 3 + (-12) * x ^ 2 + 0 * x + 5) (Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop) (by fun_prop) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx : 1 < x := hx
  rw [(hasDerivAt_outer 8 (-12) 0 5 x).deriv]
  have : 0 < x ^ 2 + 2 * x - 2 := by nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℝ) < x) this]

/-- x ≤ -1 - √3 で 3x⁴ + 8x³ - 12x² + 5 は減少（12x < 0，(x + 1)² - 3 > 0 より f'(x) < 0）。 -/
theorem outer_strictAntiOn_Iic :
    StrictAntiOn (fun x : ℝ ↦ 3 * x ^ 4 + 8 * x ^ 3 + (-12) * x ^ 2 + 0 * x + 5)
      (Iic (-1 - √3)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (by fun_prop) ?_
  intro x hx
  rw [interior_Iic] at hx
  have hx : x < -1 - √3 := hx
  rw [(hasDerivAt_outer 8 (-12) 0 5 x).deriv]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs₀ := Real.sqrt_nonneg 3
  have : 0 < (x + 1) ^ 2 - 3 := by nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℝ) < -x) this]

/-- -1 - √3 ≤ x ≤ -1 で 3x⁴ + 8x³ - 12x² + 5 は増加（12x < 0，(x + 1)² - 3 < 0 より f'(x) > 0）。 -/
theorem outer_strictMonoOn_Icc :
    StrictMonoOn (fun x : ℝ ↦ 3 * x ^ 4 + 8 * x ^ 3 + (-12) * x ^ 2 + 0 * x + 5)
      (Icc (-1 - √3) (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_outer 8 (-12) 0 5 x).deriv]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs₀ := Real.sqrt_nonneg 3
  have : (x + 1) ^ 2 - 3 < 0 := by nlinarith [hx.1, hx.2]
  nlinarith [mul_pos (by linarith [hx.2] : (0 : ℝ) < -x) (neg_pos.2 this)]

/-- x₀ = -1 - √3 は x₀² + 2x₀ - 2 = 0 を満たすので，次数下げにより
3x₀⁴ + 8x₀³ - 12x₀² + 5 = 24x₀ - 15 = -39 - 24√3。 -/
theorem outer_at_min :
    3 * (-1 - √3) ^ 4 + 8 * (-1 - √3) ^ 3 + (-12) * (-1 - √3) ^ 2 + 0 * (-1 - √3) + 5 =
      -39 - 24 * √3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  set x₀ := -1 - √3 with hx₀
  have h₂ : x₀ ^ 2 = -2 * x₀ + 2 := by rw [hx₀]; linear_combination hs
  have h₃ : x₀ ^ 3 = 6 * x₀ - 4 := by linear_combination (x₀ - 2) * h₂
  have h₄ : x₀ ^ 4 = -16 * x₀ + 12 := by linear_combination x₀ * h₃ + 6 * h₂
  rw [h₄, h₃, h₂, hx₀]
  ring

/-- f(-1 - √3) = -39 - 24√3。 -/
theorem f_at_min : f 8 (-12) 0 5 (-1 - √3) = -39 - 24 * √3 := by
  have hs : 1 < √3 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [f_of_one_lt_abs (by rw [abs_of_neg (by linarith)]; linarith), outer_at_min]

/-- 3つの区間の最小値を比べると，x ≠ -1 - √3 ならば f(x) > -39 - 24√3。 -/
theorem lt_f_of_ne {x : ℝ} (hx : x ≠ -1 - √3) : -39 - 24 * √3 < f 8 (-12) 0 5 x := by
  have hs₀ := Real.sqrt_nonneg 3
  by_cases h : |x| ≤ 1
  · -- -1 ≤ x ≤ 1 では f(x) ≥ -12
    rw [f_of_abs_le h]
    linarith [inner_ge (abs_le.1 h)]
  push Not at h
  rw [f_of_one_lt_abs h]
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; norm_num at h) with hneg | hpos
  · -- x < -1：x = -1 - √3 の前後で減少から増加に変わる
    rw [abs_of_neg hneg] at h
    rw [← outer_at_min]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact outer_strictAntiOn_Iic hlt.le (le_refl _) hlt
    · exact outer_strictMonoOn_Icc ⟨le_refl _, by linarith⟩ ⟨hgt.le, by linarith⟩ hgt
  · -- x > 1 では f(x) ≥ f(1) = 4
    rw [abs_of_pos hpos] at h
    have := outer_monotoneOn_Ici (le_refl _) (Set.mem_Ici.2 h.le) h.le
    norm_num at this
    linarith

/-- (2) f がすべての x で微分可能であるとき，f(x) の最小値は -39 - 24√3，それを与える x の値は
-1 - √3。 -/
theorem part2 (a b c d : ℝ) (h : Differentiable ℝ (f a b c d)) :
    IsLeast (Set.range (f a b c d)) (-39 - 24 * √3) ∧
      ∀ x, IsMinimizer a b c d x ↔ x = -1 - √3 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (part1 a b c d).1 h
  have hleast : IsLeast (Set.range (f 8 (-12) 0 5)) (-39 - 24 * √3) := by
    refine ⟨⟨_, f_at_min⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = -1 - √3
    · rw [hx, f_at_min]
    · exact (lt_f_of_ne hx).le
  refine ⟨hleast, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · by_contra hne
    have := hx.2 ⟨_, f_at_min⟩
    linarith [lt_f_of_ne hne]
  · rintro rfl
    rw [IsMinimizer, f_at_min]
    exact hleast

namespace Alt.Factorization

/-- 8x³ - 6x² + 2 - (-12) = (x + 1)(8x² - 14x + 14)。 -/
theorem inner_add_twelve (x : ℝ) :
    8 * x ^ 3 - 6 * x ^ 2 + 2 - (-12) = (x + 1) * (8 * x ^ 2 - 14 * x + 14) := by
  ring

/-- x ≥ -1 ならば 8x³ - 6x² + 2 ≥ -12（8x² - 14x + 14 > 0 による）。 -/
theorem neg_twelve_le_inner {x : ℝ} (hx : -1 ≤ x) : -12 ≤ 8 * x ^ 3 - 6 * x ^ 2 + 2 := by
  have hq : 0 < 8 * x ^ 2 - 14 * x + 14 := by nlinarith [sq_nonneg (8 * x - 7)]
  have := inner_add_twelve x
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x + 1) hq.le]

/-- 3x⁴ + 8x³ - 12x² + 5 - (-39 - 24√3) = (x + 1 + √3)²(3x² + (2 - 6√3)x + 8 + 2√3)。 -/
theorem outer_sub_min (x : ℝ) :
    3 * x ^ 4 + 8 * x ^ 3 + (-12) * x ^ 2 + 0 * x + 5 - (-39 - 24 * √3) =
      (x - (-1 - √3)) ^ 2 * (3 * x ^ 2 + (2 - 6 * √3) * x + 8 + 2 * √3) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linear_combination (9 * x ^ 2 + 6 * (1 + √3) * x - 2 * √3 - 12) * hs

/-- 3x² + (2 - 6√3)x + 8 + 2√3 > 0（判別式 16 - 48√3 < 0）。 -/
theorem quadratic_pos (x : ℝ) : 0 < 3 * x ^ 2 + (2 - 6 * √3) * x + 8 + 2 * √3 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs₁ : 1 < √3 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [sq_nonneg (3 * x + 1 - 3 * √3)]

/-- x ≠ -1 - √3 ならば 3x⁴ + 8x³ - 12x² + 5 > -39 - 24√3。 -/
theorem lt_outer_of_ne {x : ℝ} (hx : x ≠ -1 - √3) :
    -39 - 24 * √3 < 3 * x ^ 4 + 8 * x ^ 3 + (-12) * x ^ 2 + 0 * x + 5 := by
  have h := outer_sub_min x
  have : 0 < (x - (-1 - √3)) ^ 2 := by
    have : x - (-1 - √3) ≠ 0 := sub_ne_zero.2 hx
    positivity
  nlinarith [mul_pos this (quadratic_pos x)]

/-- x ≠ -1 - √3 ならば f(x) > -39 - 24√3（|x| ≤ 1 では f(x) ≥ -12，|x| > 1 では上の因数分解）。 -/
theorem lt_f_of_ne' {x : ℝ} (hx : x ≠ -1 - √3) : -39 - 24 * √3 < f 8 (-12) 0 5 x := by
  have hs₀ := Real.sqrt_nonneg 3
  by_cases h : |x| ≤ 1
  · rw [f_of_abs_le h]
    linarith [neg_twelve_le_inner (abs_le.1 h).1]
  · rw [f_of_one_lt_abs (not_le.1 h)]
    exact lt_outer_of_ne hx

/-- (2) 別解（差の因数分解）：f がすべての x で微分可能であるとき，f(x) の最小値は -39 - 24√3，
それを与える x の値は -1 - √3。 -/
theorem part2 (a b c d : ℝ) (h : Differentiable ℝ (f a b c d)) :
    IsLeast (Set.range (f a b c d)) (-39 - 24 * √3) ∧
      ∀ x, IsMinimizer a b c d x ↔ x = -1 - √3 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (part1 a b c d).1 h
  have hleast : IsLeast (Set.range (f 8 (-12) 0 5)) (-39 - 24 * √3) := by
    refine ⟨⟨_, f_at_min⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : x = -1 - √3
    · rw [hx, f_at_min]
    · exact (lt_f_of_ne' hx).le
  refine ⟨hleast, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · by_contra hne
    have := hx.2 ⟨_, f_at_min⟩
    linarith [lt_f_of_ne' hne]
  · rintro rfl
    rw [IsMinimizer, f_at_min]
    exact hleast

end Alt.Factorization

namespace Alt.DoubleRoot

open Polynomial

/-- 差 h = g - p について，つなぎ目の4条件から h(1) = 0，h'(1) = 0，h(-1) = 0，h'(-1) = 0
が従う。 -/
theorem isRoot_of_glue {a b c d : ℝ} {h : ℝ[X]}
    (hh : h = C 3 * X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d -
      (C 8 * X ^ 3 - C 6 * X ^ 2 + C 2))
    (h₁ : 3 + a + b + c + d = 4) (h₂ : 12 + 3 * a + 2 * b + c = 12)
    (h₃ : 3 - a + b - c + d = -12) (h₄ : -12 + 3 * a - 2 * b + c = 36) :
    h.IsRoot 1 ∧ (derivative h).IsRoot 1 ∧ h.IsRoot (-1) ∧ (derivative h).IsRoot (-1) := by
  subst hh
  simp only [IsRoot, derivative_sub, derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X,
    derivative_C, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- h(t) = 0，h'(t) = 0（x = t が重根）ならば，h は (x - t)² で割り切れる。 -/
theorem sq_dvd_of_isRoot {h : ℝ[X]} {t : ℝ} (h0 : h ≠ 0) (hr : h.IsRoot t)
    (hr' : (derivative h).IsRoot t) : (X - C t) ^ 2 ∣ h :=
  (pow_dvd_pow _ ((one_lt_rootMultiplicity_iff_isRoot h0).2 ⟨hr, hr'⟩)).trans
    (pow_rootMultiplicity_dvd h t)

/-- (x - 1)² と (x + 1)² は互いに素なので，h が両方で割り切れれば (x - 1)²(x + 1)² で割り切れる。 -/
theorem mul_dvd_of_sq_dvd {h : ℝ[X]} (h₁ : (X - C 1) ^ 2 ∣ h) (h₂ : (X - C (-1)) ^ 2 ∣ h) :
    (X - C 1) ^ 2 * (X - C (-1)) ^ 2 ∣ h :=
  (isCoprime_X_sub_C_of_isUnit_sub (by norm_num : IsUnit ((1 : ℝ) - -1))).pow.mul_dvd h₁ h₂

/-- h は 4 次以下の式で (x - 1)²(x + 1)²（最高次の係数 1 の 4 次式）で割り切れるので，
h = k(x - 1)²(x + 1)²（k は h の最高次の係数）。 -/
theorem eq_C_mul_of_dvd {a b c d : ℝ} {h : ℝ[X]}
    (hh : h = C 3 * X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d -
      (C 8 * X ^ 3 - C 6 * X ^ 2 + C 2))
    (hdvd : (X - C 1) ^ 2 * (X - C (-1)) ^ 2 ∣ h) :
    h = C h.leadingCoeff * ((X - C 1) ^ 2 * (X - C (-1)) ^ 2) := by
  refine eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (by monicity!) hdvd ?_
  have hdeg : ((X - C (1 : ℝ)) ^ 2 * (X - C (-1)) ^ 2).natDegree = 4 := by compute_degree!
  rw [hdeg, hh]
  compute_degree

/-- h = k(x - 1)²(x + 1)² = k(x⁴ - 2x² + 1) の係数を比べると k = 3，a = 8，b = -12，c = 0，d = 5。 -/
theorem coeffs_of_eq {a b c d k : ℝ} {h : ℝ[X]}
    (hh : h = C 3 * X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d -
      (C 8 * X ^ 3 - C 6 * X ^ 2 + C 2))
    (he : h = C k * ((X - C 1) ^ 2 * (X - C (-1)) ^ 2)) :
    k = 3 ∧ a = 8 ∧ b = -12 ∧ c = 0 ∧ d = 5 := by
  have hP : (X - C (1 : ℝ)) ^ 2 * (X - C (-1)) ^ 2 = X ^ 4 - C 2 * X ^ 2 + 1 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hP, hh] at he
  have e n := congrArg (fun p : ℝ[X] ↦ p.coeff n) he
  have e₄ := e 4
  have e₃ := e 3
  have e₂ := e 2
  have e₁ := e 1
  have e₀ := e 0
  simp [coeff_X, coeff_C, coeff_X_pow, coeff_one] at e₄ e₃ e₂ e₁ e₀
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- (1) 別解（重根による因数分解）：f がすべての x で微分可能であるのは，a = 8，b = -12，c = 0，
d = 5 のときに限る。 -/
theorem part1 (a b c d : ℝ) :
    Differentiable ℝ (f a b c d) ↔ a = 8 ∧ b = -12 ∧ c = 0 ∧ d = 5 := by
  refine ⟨fun hd ↦ ?_, (Problem03.part1 a b c d).2⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := glue hd
  -- h = g - p とおく
  set h : ℝ[X] := C 3 * X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d -
    (C 8 * X ^ 3 - C 6 * X ^ 2 + C 2) with hh
  obtain ⟨r₁, r₁', r₂, r₂'⟩ := isRoot_of_glue hh h₁ h₂ h₃ h₄
  -- h の x⁴ の係数は 3 なので h ≠ 0
  have h0 : h ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℝ[X] ↦ p.coeff 4) h0
    simp [hh, coeff_X_pow] at this
  have hdvd := mul_dvd_of_sq_dvd (sq_dvd_of_isRoot h0 r₁ r₁') (sq_dvd_of_isRoot h0 r₂ r₂')
  obtain ⟨-, hc⟩ := coeffs_of_eq hh (eq_C_mul_of_dvd hh hdvd)
  exact hc

end Alt.DoubleRoot

end NyushiMath.Tohoku.Y2026.Science.Problem03
