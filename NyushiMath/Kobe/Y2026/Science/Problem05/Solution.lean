module

public import Mathlib
import NyushiMath.Lib.Triangle

/-!
# 神戸大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem05

open MeasureTheory

/-- 条件：複素数 α は (1 + r²)α² - 2α + 1 = 0 をみたす。 -/
def IsRoot (r : ℝ) (α : ℂ) : Prop := (1 + (r : ℂ) ^ 2) * α ^ 2 - 2 * α + 1 = 0

/-- (1) の条件：中心 c，半径 ρ の円 C について，すべての正の実数 r に対して，
(1 + r²)α² - 2α + 1 = 0 をみたす A(α) は C 上にある。 -/
def IsC (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ α : ℂ, IsRoot r α → α ∈ Metric.sphere c ρ

/-- 三角形 OAB（O(0)，A(α)，B(1)）の面積。 -/
noncomputable def area (α : ℂ) : ℝ := (volume (convexHull ℝ {0, α, 1})).toReal

/-- t に対する三角形 OAB の面積が S：r = te^{-t} に対して (1 + r²)α² - 2α + 1 = 0 をみたす α で，
三角形 OAB の面積が S のものがある。 -/
def IsS (t S : ℝ) : Prop := ∃ α : ℂ, IsRoot (t * Real.exp (-t)) α ∧ area α = S

/-- (2) の対象：t が正の実数全体を動くときの三角形 OAB の面積の値全体。 -/
def areas : Set ℝ := {S | ∃ t, 0 < t ∧ IsS t S}

/-- (2) の対象：三角形 OAB の面積の最大値を与える t。 -/
def IsMaximizer (t : ℝ) : Prop := 0 < t ∧ ∃ S, IsS t S ∧ IsGreatest areas S

open Complex

/-- 解の公式：(1 + r²)α² - 2α + 1 = 0 の解は α = 1/(1 + r²) ± r/(1 + r²) i。 -/
theorem isRoot_iff (r : ℝ) (α : ℂ) :
    IsRoot r α ↔ α = ((1 / (1 + r ^ 2) : ℝ) : ℂ) + ((r / (1 + r ^ 2) : ℝ) : ℂ) * I ∨
      α = ((1 / (1 + r ^ 2) : ℝ) : ℂ) - ((r / (1 + r ^ 2) : ℝ) : ℂ) * I := by
  have hr : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  have ha : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hr
  -- 判別式は 4 - 4(1 + r²) = (2ri)²。
  have hd : discrim (1 + (r : ℂ) ^ 2) (-2) 1 = (2 * r * I) * (2 * r * I) := by
    rw [discrim]
    ring_nf
    rw [I_sq]
    ring
  rw [IsRoot, show (1 + (r : ℂ) ^ 2) * α ^ 2 - 2 * α + 1 =
    (1 + (r : ℂ) ^ 2) * (α * α) + (-2) * α + 1 by ring, quadratic_eq_zero_iff ha hd]
  have e₁ : (-(-2) + 2 * r * I) / (2 * (1 + (r : ℂ) ^ 2)) =
      ((1 / (1 + r ^ 2) : ℝ) : ℂ) + ((r / (1 + r ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    field_simp
  have e₂ : (-(-2) - 2 * r * I) / (2 * (1 + (r : ℂ) ^ 2)) =
      ((1 / (1 + r ^ 2) : ℝ) : ℂ) - ((r / (1 + r ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    field_simp
  rw [e₁, e₂]

/-- 解 α = x + yi の実部と虚部は x = 1/(1 + r²)，y = ±r/(1 + r²)。 -/
theorem re_im_of_isRoot {r : ℝ} {α : ℂ} (h : IsRoot r α) :
    α.re = 1 / (1 + r ^ 2) ∧ (α.im = r / (1 + r ^ 2) ∨ α.im = -(r / (1 + r ^ 2))) := by
  rcases (isRoot_iff r α).1 h with rfl | rfl <;>
    simp only [add_re, sub_re, add_im, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im] <;>
    norm_num

/-- A は円 (x - 1/2)² + y² = 1/4 上にある：x² + y² = x より。 -/
theorem dist_half_of_isRoot {r : ℝ} {α : ℂ} (h : IsRoot r α) : dist α (1 / 2) = 1 / 2 := by
  obtain ⟨hx, hy⟩ := re_im_of_isRoot h
  have hr : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  have hy2 : α.im ^ 2 = (r / (1 + r ^ 2)) ^ 2 := by
    rcases hy with hy | hy <;> rw [hy]
    ring
  have hsq : (α.re - 1 / 2) ^ 2 + α.im ^ 2 = (1 / 2) ^ 2 := by
    rw [hy2, hx]
    field_simp
    ring
  rw [dist_eq_re_im]
  simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, sub_zero]
  rw [hsq, Real.sqrt_sq (by norm_num)]

/-- 中心 1/2，半径 1/2 の円は条件をみたす。 -/
theorem isC_half : IsC (1 / 2) (1 / 2) :=
  fun _ _ _ h ↦ Metric.mem_sphere.2 (dist_half_of_isRoot h)

/-- 条件をみたす円は中心 1/2，半径 1/2 のものに限る：r = 1 のときの2つの A と
r = 2 のときの A の3点を通る円はただ1つ。 -/
theorem eq_half_of_isC {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : IsC c ρ) : c = 1 / 2 ∧ ρ = 1 / 2 := by
  have hpt : ∀ r : ℝ, 0 < r → ∀ α : ℂ, IsRoot r α →
      (α.re - c.re) ^ 2 + (α.im - c.im) ^ 2 = ρ ^ 2 := fun r hr α hα ↦ by
    have := Metric.mem_sphere.1 (h r hr α hα)
    rw [dist_eq_re_im] at this
    rw [← this, Real.sq_sqrt (by positivity)]
  have h₁ := hpt 1 one_pos _ ((isRoot_iff 1 _).2 (Or.inl rfl))
  have h₂ := hpt 1 one_pos _ ((isRoot_iff 1 _).2 (Or.inr rfl))
  have h₃ := hpt 2 two_pos _ ((isRoot_iff 2 _).2 (Or.inl rfl))
  norm_num at h₁ h₂ h₃
  -- 前の2式から c は実数，3式目から c = 1/2，ρ² = 1/4。
  have hb : c.im = 0 := by nlinarith
  rw [hb] at h₁ h₃
  have ha : c.re = 1 / 2 := by nlinarith
  rw [ha] at h₁
  refine ⟨Complex.ext (by simp [ha]) (by simp [hb]), ?_⟩
  nlinarith

/-- (1) 条件をみたす円 C は存在し，その中心は 1/2，半径は 1/2 である。 -/
theorem part1 : {p : ℂ × ℝ | 0 < p.2 ∧ IsC p.1 p.2} = {(1 / 2, 1 / 2)} := by
  ext ⟨c, ρ⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hρ, h⟩
    exact eq_half_of_isC hρ h
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num, isC_half⟩

/-- 三角形 OAB の面積は ½·OB·|Im α| = |Im α|/2（辺 OB は実軸上にある）。 -/
theorem area_eq (α : ℂ) : area α = |α.im| / 2 := by
  -- ℂ を ℝ × ℝ と同一視して，三角形の面積公式を使う。
  have himg : (equivRealProdLm : ℂ →ₗ[ℝ] ℝ × ℝ) '' convexHull ℝ {0, α, 1} =
      convexHull ℝ {(0 : ℝ × ℝ), (α.re, α.im), (1, 0)} := by
    rw [LinearMap.image_convexHull]
    simp [Set.image_insert_eq]
    rfl
  have hset : convexHull ℝ {0, α, 1} = measurableEquivRealProd ⁻¹'
      convexHull ℝ {(0 : ℝ × ℝ), (α.re, α.im), (1, 0)} := by
    rw [← himg]
    exact (Set.preimage_image_eq _ equivRealProdLm.injective).symm
  rw [area, hset, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    NyushiMath.area_triangle_origin]
  simp

/-- r > 0 のとき，三角形 OAB の面積は S = r/(2(1 + r²))。 -/
theorem area_of_isRoot {r : ℝ} (hr : 0 < r) {α : ℂ} (h : IsRoot r α) :
    area α = r / (2 * (1 + r ^ 2)) := by
  have hpos : 0 < r / (1 + r ^ 2) := by positivity
  rw [area_eq]
  rcases (re_im_of_isRoot h).2 with hy | hy
  · rw [hy, abs_of_pos hpos]
    field_simp
  · rw [hy, abs_neg, abs_of_pos hpos]
    field_simp

/-- t > 0 のとき，三角形 OAB の面積が S であることは S = r/(2(1 + r²))（r = te^{-t}）と同値。 -/
theorem isS_iff {t S : ℝ} (ht : 0 < t) :
    IsS t S ↔ S = t * Real.exp (-t) / (2 * (1 + (t * Real.exp (-t)) ^ 2)) := by
  have hr : 0 < t * Real.exp (-t) := by positivity
  constructor
  · rintro ⟨α, hα, rfl⟩
    exact area_of_isRoot hr hα
  · rintro rfl
    have hα := (isRoot_iff (t * Real.exp (-t)) _).2 (Or.inl rfl)
    exact ⟨_, hα, area_of_isRoot hr hα⟩

/-- dr/dt = e^{-t} - te^{-t} = (1 - t)e^{-t}。 -/
theorem hasDerivAt_mul_exp_neg (t : ℝ) :
    HasDerivAt (fun t ↦ t * Real.exp (-t)) ((1 - t) * Real.exp (-t)) t := by
  refine ((hasDerivAt_id' t).mul ((hasDerivAt_neg t).exp)).congr_deriv ?_
  ring

/-- r = te^{-t} は 0 ≤ t ≤ 1 で増加する（0 < t < 1 で dr/dt > 0）。 -/
theorem strictMonoOn_mul_exp_neg : StrictMonoOn (fun t ↦ t * Real.exp (-t)) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (by fun_prop) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_mul_exp_neg t).deriv]
  exact mul_pos (by linarith [ht.2]) (Real.exp_pos _)

/-- r = te^{-t} は t ≥ 1 で減少する（t > 1 で dr/dt < 0）。 -/
theorem strictAntiOn_mul_exp_neg : StrictAntiOn (fun t ↦ t * Real.exp (-t)) (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (by fun_prop) fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(hasDerivAt_mul_exp_neg t).deriv]
  exact mul_neg_of_neg_of_pos (by linarith [Set.mem_Ioi.1 ht]) (Real.exp_pos _)

/-- 増減表より，t > 0，t ≠ 1 のとき r = te^{-t} < e^{-1}（r は t = 1 で最大値 e^{-1} をとる）。 -/
theorem mul_exp_neg_lt {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) : t * Real.exp (-t) < Real.exp (-1) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · simpa using strictMonoOn_mul_exp_neg ⟨ht.le, h.le⟩ ⟨zero_le_one, le_rfl⟩ h
  · simpa using strictAntiOn_mul_exp_neg (Set.mem_Ici.2 le_rfl : (1 : ℝ) ∈ Set.Ici 1) h.le h

/-- t > 0 のとき 0 < r = te^{-t} ≤ e^{-1}。 -/
theorem mul_exp_neg_le {t : ℝ} (ht : 0 < t) : t * Real.exp (-t) ≤ Real.exp (-1) := by
  rcases eq_or_ne t 1 with rfl | h1
  · simp
  · exact (mul_exp_neg_lt ht h1).le

/-- dS/dr = (1 - r²)/(2(1 + r²)²)。 -/
theorem hasDerivAt_area (r : ℝ) :
    HasDerivAt (fun r ↦ r / (2 * (1 + r ^ 2))) ((1 - r ^ 2) / (2 * (1 + r ^ 2) ^ 2)) r := by
  have hd : (2 * (1 + r ^ 2)) ≠ 0 := by positivity
  refine ((hasDerivAt_id' r).div (((hasDerivAt_pow 2 r).const_add 1).const_mul 2) hd).congr_deriv ?_
  field_simp
  ring

/-- S = r/(2(1 + r²)) は 0 ≤ r ≤ 1 で増加する（0 < r < 1 で dS/dr > 0）。 -/
theorem strictMonoOn_area : StrictMonoOn (fun r : ℝ ↦ r / (2 * (1 + r ^ 2))) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun x _ ↦ (hasDerivAt_area x).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [(hasDerivAt_area r).deriv]
  have : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  positivity

/-- r = e^{-1} のとき S = e^{-1}/(2(1 + e^{-2})) = e/(2(e² + 1))。 -/
theorem area_exp_neg_one :
    Real.exp (-1) / (2 * (1 + Real.exp (-1) ^ 2)) = Real.exp 1 / (2 * (Real.exp 1 ^ 2 + 1)) := by
  rw [Real.exp_neg]
  have := Real.exp_pos 1
  field_simp

/-- (2) t > 0 における三角形 OAB の面積の最大値は e/(2(e² + 1))，それを与える t の値は 1。 -/
theorem part2 :
    IsGreatest areas (Real.exp 1 / (2 * (Real.exp 1 ^ 2 + 1))) ∧ ∀ t, IsMaximizer t ↔ t = 1 := by
  -- 0 < r ≤ e^{-1} < 1 なので，r を [0, 1] の点とみてよい。
  have he : Real.exp (-1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, (Real.exp_lt_one_iff.2 (by norm_num)).le⟩
  have hmem : ∀ t : ℝ, 0 < t → t * Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨by positivity, (mul_exp_neg_le ht).trans he.2⟩
  have hS1 : IsS 1 (Real.exp 1 / (2 * (Real.exp 1 ^ 2 + 1))) := by
    rw [isS_iff one_pos, one_mul, area_exp_neg_one]
  have hgr : IsGreatest areas (Real.exp 1 / (2 * (Real.exp 1 ^ 2 + 1))) := by
    refine ⟨⟨1, one_pos, hS1⟩, ?_⟩
    rintro S ⟨t, ht, hS⟩
    rw [(isS_iff ht).1 hS, ← area_exp_neg_one]
    exact strictMonoOn_area.monotoneOn (hmem t ht) he (mul_exp_neg_le ht)
  refine ⟨hgr, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨ht, S, hS, hSg⟩
    have h := hSg.unique hgr
    rw [(isS_iff ht).1 hS, ← area_exp_neg_one] at h
    by_contra h1
    exact (strictMonoOn_area (hmem t ht) he (mul_exp_neg_lt ht h1)).ne h
  · rintro rfl
    exact ⟨one_pos, _, hS1, hgr⟩

namespace Alt.Inversion

/-- 1/α = 1 ± ri なので，1/α の実部は 1：β = 1/α は β² - 2β + (1 + r²) = 0，
すなわち (β - 1)² = (ri)² をみたす。 -/
theorem inv_re_of_isRoot {r : ℝ} {α : ℂ} (h : IsRoot r α) : α ≠ 0 ∧ (α⁻¹).re = 1 := by
  have hα : α ≠ 0 := by
    rintro rfl
    simp [IsRoot] at h
  refine ⟨hα, ?_⟩
  set β := α⁻¹ with hβ
  have hβα : β * α = 1 := inv_mul_cancel₀ hα
  have hsq : (β - 1) ^ 2 = (r * I) ^ 2 := by
    rw [IsRoot] at h
    rw [mul_pow, I_sq]
    linear_combination β ^ 2 * h - ((1 + (r : ℂ) ^ 2) * (β * α + 1) - 2 * β) * hβα
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
  · simpa using congrArg re (sub_eq_iff_eq_add.1 h')
  · simpa using congrArg re (sub_eq_iff_eq_add.1 h')

/-- 1/α の実部が 1 なら，A は円 |z - 1/2| = 1/2 上にある：直線 Re w = 1 上の点 w = 1/α は
0 と 2 から等距離なので，|α - 1/2| = |2 - w|/(2|w|) = 1/2。 -/
theorem dist_half_of_inv_re {α : ℂ} (hα : α ≠ 0) (h : (α⁻¹).re = 1) :
    dist α (1 / 2) = 1 / 2 := by
  set β := α⁻¹ with hβ
  have hβ0 : β ≠ 0 := inv_ne_zero hα
  have hβn : ‖β‖ ≠ 0 := norm_ne_zero_iff.2 hβ0
  -- |2 - β| = |β|。
  have heq : ‖2 - β‖ = ‖β‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
      normSq_apply]
    simp only [sub_re, sub_im, h]
    norm_num
  have hαβ : α - 1 / 2 = (2 - β) / (2 * β) := by
    rw [hβ]
    field_simp
  rw [dist_eq, hαβ, norm_div, norm_mul, heq, Complex.norm_two]
  field_simp

/-- (1) 別解（1/α の実部）：条件をみたす円 C は存在し，その中心は 1/2，半径は 1/2 である。 -/
theorem part1 : {p : ℂ × ℝ | 0 < p.2 ∧ IsC p.1 p.2} = {(1 / 2, 1 / 2)} := by
  ext ⟨c, ρ⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hρ, h⟩
    exact eq_half_of_isC hρ h
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, fun r _ α h ↦ Metric.mem_sphere.2 ?_⟩
    obtain ⟨hα, hre⟩ := inv_re_of_isRoot h
    exact dist_half_of_inv_re hα hre

end Alt.Inversion

namespace Alt.Circle

/-- A は (1) の円 C 上にあるので，(Im α)² = 1/4 - (Re α - 1/2)²。 -/
theorem im_sq_of_isRoot {r : ℝ} {α : ℂ} (h : IsRoot r α) :
    α.im ^ 2 = 1 / 4 - (α.re - 1 / 2) ^ 2 := by
  have h2 := congrArg (· ^ 2) (dist_half_of_isRoot h)
  simp only [dist_eq_re_im] at h2
  rw [Real.sq_sqrt (by positivity)] at h2
  norm_num at h2
  linarith

/-- 0 < r < s ≤ 1 のとき，Re α = 1/(1 + r²) は 1/2 以上で r について減少するので，
A は円 C 上を最高点（Re α = 1/2）に近づき，三角形 OAB の面積 |Im α|/2 は増加する。 -/
theorem strictMonoOn_area_Ioc :
    StrictMonoOn (fun r : ℝ ↦ r / (2 * (1 + r ^ 2))) (Set.Ioc 0 1) := by
  intro r hr s hs hrs
  have hα := (isRoot_iff r _).2 (Or.inl rfl)
  have hβ := (isRoot_iff s _).2 (Or.inl rfl)
  set α := ((1 / (1 + r ^ 2) : ℝ) : ℂ) + ((r / (1 + r ^ 2) : ℝ) : ℂ) * I
  set β := ((1 / (1 + s ^ 2) : ℝ) : ℂ) + ((s / (1 + s ^ 2) : ℝ) : ℂ) * I
  simp only
  rw [← area_of_isRoot hr.1 hα, ← area_of_isRoot hs.1 hβ, area_eq, area_eq]
  have hxα := (re_im_of_isRoot hα).1
  have hxβ := (re_im_of_isRoot hβ).1
  -- 1/2 ≤ Re β < Re α。
  have h₁ : 1 / 2 ≤ β.re := by
    rw [hxβ, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [hs.2, hs.1]
  have h₂ : β.re < α.re := by
    rw [hxα, hxβ]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [hr.1])
  have h₃ : α.im ^ 2 < β.im ^ 2 := by
    rw [im_sq_of_isRoot hα, im_sq_of_isRoot hβ]
    nlinarith
  have := sq_lt_sq.1 h₃
  linarith

/-- (2) 別解（円 C 上の位置）：t > 0 における三角形 OAB の面積の最大値は e/(2(e² + 1))，
それを与える t の値は 1。 -/
theorem part2 :
    IsGreatest areas (Real.exp 1 / (2 * (Real.exp 1 ^ 2 + 1))) ∧ ∀ t, IsMaximizer t ↔ t = 1 := by
  -- 0 < r ≤ e^{-1} < 1。
  have he : Real.exp (-1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, (Real.exp_lt_one_iff.2 (by norm_num)).le⟩
  have hmem : ∀ t : ℝ, 0 < t → t * Real.exp (-t) ∈ Set.Ioc (0 : ℝ) 1 := fun t ht ↦
    ⟨by positivity, (mul_exp_neg_le ht).trans he.2⟩
  have hS1 : IsS 1 (Real.exp 1 / (2 * (Real.exp 1 ^ 2 + 1))) := by
    rw [isS_iff one_pos, one_mul, area_exp_neg_one]
  have hgr : IsGreatest areas (Real.exp 1 / (2 * (Real.exp 1 ^ 2 + 1))) := by
    refine ⟨⟨1, one_pos, hS1⟩, ?_⟩
    rintro S ⟨t, ht, hS⟩
    rw [(isS_iff ht).1 hS, ← area_exp_neg_one]
    exact strictMonoOn_area_Ioc.monotoneOn (hmem t ht) he (mul_exp_neg_le ht)
  refine ⟨hgr, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨ht, S, hS, hSg⟩
    have h := hSg.unique hgr
    rw [(isS_iff ht).1 hS, ← area_exp_neg_one] at h
    by_contra h1
    exact (strictMonoOn_area_Ioc (hmem t ht) he (mul_exp_neg_lt ht h1)).ne h
  · rintro rfl
    exact ⟨one_pos, _, hS1, hgr⟩

end Alt.Circle

end NyushiMath.Kobe.Y2026.Science.Problem05
