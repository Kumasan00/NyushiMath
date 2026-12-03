module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 理工学系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem05

open Filter Topology

/-- 関数 f(t) = (t² - 1)/t³（t ≠ 0 で考える）。 -/
noncomputable def f (t : ℝ) : ℝ := (t ^ 2 - 1) / t ^ 3

/-- f(t) = 1/t - 1/t³ と書き直せる。 -/
theorem f_eq_inv_sub (t : ℝ) : f t = t⁻¹ - t⁻¹ ^ 3 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [f]
  · unfold f
    field_simp

/-- t ≠ 0 で f'(t) = (3 - t²)/t⁴。 -/
theorem hasDerivAt_f {t : ℝ} (ht : t ≠ 0) : HasDerivAt f ((3 - t ^ 2) / t ^ 4) t := by
  have h := ((hasDerivAt_pow 2 t).sub_const 1).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht)
  exact h.congr_deriv (by field_simp; ring)

/-- t ≠ 0 で f'(t) = (3 - t²)/t⁴。 -/
theorem deriv_f {t : ℝ} (ht : t ≠ 0) : deriv f t = (3 - t ^ 2) / t ^ 4 :=
  (hasDerivAt_f ht).deriv

/-- 0 を含まない集合の上で f は連続。 -/
theorem continuousOn_f {s : Set ℝ} (hs : (0 : ℝ) ∉ s) : ContinuousOn f s := by
  unfold f
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    fun t ht ↦ pow_ne_zero 3 fun h ↦ hs (h ▸ ht)

/-- √3² = 3。 -/
theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- 0 < √3。 -/
theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

/-- t ≤ -√3 で f は減少。 -/
theorem strictAntiOn_Iic : StrictAntiOn f (Set.Iic (-Real.sqrt 3)) := by
  have h3 := sqrt_three_pos
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    (continuousOn_f fun h ↦ by simp at h; linarith) fun t ht ↦ ?_
  rw [interior_Iic, Set.mem_Iio] at ht
  rw [deriv_f (by linarith)]
  apply div_neg_of_neg_of_pos _ (Even.pow_pos (by decide) (by linarith))
  nlinarith [sqrt_three_sq]

/-- -√3 ≤ t < 0 で f は増加。 -/
theorem strictMonoOn_Ico : StrictMonoOn f (Set.Ico (-Real.sqrt 3) 0) := by
  have h3 := sqrt_three_pos
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (continuousOn_f fun h ↦ by simp at h) fun t ht ↦ ?_
  rw [interior_Ico, Set.mem_Ioo] at ht
  rw [deriv_f ht.2.ne]
  apply div_pos _ (Even.pow_pos (by decide) ht.2.ne)
  nlinarith [sqrt_three_sq]

/-- 0 < t ≤ √3 で f は増加。 -/
theorem strictMonoOn_Ioc : StrictMonoOn f (Set.Ioc 0 (Real.sqrt 3)) := by
  have h3 := sqrt_three_pos
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (continuousOn_f fun h ↦ by simp at h) fun t ht ↦ ?_
  rw [interior_Ioc, Set.mem_Ioo] at ht
  rw [deriv_f ht.1.ne']
  apply div_pos _ (Even.pow_pos (by decide) ht.1.ne')
  nlinarith [sqrt_three_sq]

/-- t ≥ √3 で f は減少。 -/
theorem strictAntiOn_Ici : StrictAntiOn f (Set.Ici (Real.sqrt 3)) := by
  have h3 := sqrt_three_pos
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuousOn_f fun h ↦ by simp at h; linarith) fun t ht ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  rw [deriv_f (by linarith)]
  apply div_neg_of_neg_of_pos _ (Even.pow_pos (by decide) (by linarith))
  nlinarith [sqrt_three_sq]

/-- f(√3) = 2√3/9。 -/
theorem f_sqrt_three : f (Real.sqrt 3) = 2 * Real.sqrt 3 / 9 := by
  have h3 := sqrt_three_pos
  have h := sqrt_three_sq
  unfold f
  rw [div_eq_iff (by positivity)]
  nlinarith

/-- f(-√3) = -2√3/9。 -/
theorem f_neg_sqrt_three : f (-Real.sqrt 3) = -(2 * Real.sqrt 3 / 9) := by
  rw [← f_sqrt_three]
  unfold f
  rw [neg_sq, Odd.neg_pow (by decide), div_neg]

/-- t → -0 のとき 1/t³ → -∞。 -/
theorem tendsto_inv_pow_three_nhdsLT :
    Tendsto (fun t : ℝ ↦ (t ^ 3)⁻¹) (𝓝[<] 0) atBot := by
  refine tendsto_inv_nhdsLT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_pow 3).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ Odd.pow_neg (by decide) ht

/-- t → +0 のとき 1/t³ → +∞。 -/
theorem tendsto_inv_pow_three_nhdsGT :
    Tendsto (fun t : ℝ ↦ (t ^ 3)⁻¹) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_pow 3).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ pow_pos ht 3

/-- t² - 1 は t → 0 で -1 に収束する。 -/
theorem tendsto_sq_sub_one (l : Filter ℝ) (hl : l ≤ 𝓝 0) :
    Tendsto (fun t : ℝ ↦ t ^ 2 - 1) l (𝓝 (-1)) :=
  (((continuous_pow 2).sub continuous_const).tendsto' 0 (-1) (by norm_num)).mono_left hl

/-- (1) f は t < -√3, t > √3 で減少，-√3 < t < 0, 0 < t < √3 で増加し，t = -√3 で極小値
-2√3/9，t = √3 で極大値 2√3/9 をとり，f(±1) = 0，t → ±∞ で 0 に収束，t → -0 で +∞，
t → +0 で -∞ に発散する。 -/
theorem part1 :
    StrictAntiOn f (Set.Iio (-Real.sqrt 3)) ∧ StrictMonoOn f (Set.Ioo (-Real.sqrt 3) 0) ∧
      StrictMonoOn f (Set.Ioo 0 (Real.sqrt 3)) ∧ StrictAntiOn f (Set.Ioi (Real.sqrt 3)) ∧
      IsLocalMin f (-Real.sqrt 3) ∧ f (-Real.sqrt 3) = -(2 * Real.sqrt 3 / 9) ∧
      IsLocalMax f (Real.sqrt 3) ∧ f (Real.sqrt 3) = 2 * Real.sqrt 3 / 9 ∧
      f 1 = 0 ∧ f (-1) = 0 ∧
      Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧
      Tendsto f (𝓝[<] 0) atTop ∧ Tendsto f (𝓝[>] 0) atBot := by
  have h3 := sqrt_three_pos
  have hf : f = fun t ↦ t⁻¹ - t⁻¹ ^ 3 := funext f_eq_inv_sub
  have hf' : f = fun t ↦ (t ^ 2 - 1) * (t ^ 3)⁻¹ := rfl
  refine ⟨strictAntiOn_Iic.mono Set.Iio_subset_Iic_self,
    strictMonoOn_Ico.mono Set.Ioo_subset_Ico_self,
    strictMonoOn_Ioc.mono Set.Ioo_subset_Ioc_self,
    strictAntiOn_Ici.mono Set.Ioi_subset_Ici_self, ?_, f_neg_sqrt_three, ?_, f_sqrt_three,
    by simp [f], by simp [f], ?_, ?_, ?_, ?_⟩
  · filter_upwards [Iio_mem_nhds (by linarith : -Real.sqrt 3 < 0)] with t ht
    rcases le_or_gt t (-Real.sqrt 3) with h | h
    · exact strictAntiOn_Iic.antitoneOn h le_rfl h
    · exact strictMonoOn_Ico.monotoneOn ⟨le_rfl, by linarith⟩ ⟨h.le, ht⟩ h.le
  · filter_upwards [Ioi_mem_nhds h3] with t ht
    rcases le_or_gt t (Real.sqrt 3) with h | h
    · exact strictMonoOn_Ioc.monotoneOn ⟨ht, h⟩ ⟨h3, le_rfl⟩ h
    · exact strictAntiOn_Ici.antitoneOn le_rfl h.le h.le
  · rw [hf]
    convert (tendsto_inv_atTop_zero (𝕜 := ℝ)).sub (tendsto_inv_atTop_zero.pow 3) using 2
    norm_num
  · rw [hf]
    convert (tendsto_inv_atBot_zero (𝕜 := ℝ)).sub (tendsto_inv_atBot_zero.pow 3) using 2
    norm_num
  · rw [hf']
    exact (tendsto_sq_sub_one _ nhdsWithin_le_nhds).neg_mul_atBot (by norm_num)
      tendsto_inv_pow_three_nhdsLT
  · rw [hf']
    exact (tendsto_sq_sub_one _ nhdsWithin_le_nhds).neg_mul_atTop (by norm_num)
      tendsto_inv_pow_three_nhdsGT

/-- 条件：x < y < z，xyz ≠ 0，x³y² - x³ = x²y³ - y³，y³z² - y³ = y²z³ - z³。 -/
def Cond (x y z : ℝ) : Prop :=
  x < y ∧ y < z ∧ x * y * z ≠ 0 ∧ x ^ 3 * y ^ 2 - x ^ 3 = x ^ 2 * y ^ 3 - y ^ 3 ∧
    y ^ 3 * z ^ 2 - y ^ 3 = y ^ 2 * z ^ 3 - z ^ 3

/-- x, y ≠ 0 のとき，x³y² - x³ = x²y³ - y³ ⟺ f(x) = f(y)（両辺を x³y³ で割る）。 -/
theorem eq_iff_f_eq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ 3 * y ^ 2 - x ^ 3 = x ^ 2 * y ^ 3 - y ^ 3 ↔ f x = f y := by
  unfold f
  rw [div_eq_div_iff (pow_ne_zero 3 hx) (pow_ne_zero 3 hy)]
  constructor <;> intro h <;> linear_combination -h

/-- 条件は x < y < z，x, y, z ≠ 0，f(x) = f(y) = f(z) と同値。 -/
theorem cond_iff {x y z : ℝ} :
    Cond x y z ↔ x < y ∧ y < z ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ f x = f y ∧ f y = f z := by
  unfold Cond
  constructor
  · rintro ⟨hxy, hyz, h0, h1, h2⟩
    obtain ⟨⟨hx, hy⟩, hz⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
    exact ⟨hxy, hyz, hx, hy, hz, (eq_iff_f_eq hx hy).1 h1, (eq_iff_f_eq hy hz).1 h2⟩
  · rintro ⟨hxy, hyz, hx, hy, hz, h1, h2⟩
    exact ⟨hxy, hyz, mul_ne_zero (mul_ne_zero hx hy) hz, (eq_iff_f_eq hx hy).2 h1,
      (eq_iff_f_eq hy hz).2 h2⟩

/-- t ≠ 0 のとき，f(t) = k ⟺ kt³ - t² + 1 = 0。 -/
theorem f_eq_iff {t k : ℝ} (ht : t ≠ 0) : f t = k ↔ k * t ^ 3 - t ^ 2 + 1 = 0 := by
  unfold f
  rw [div_eq_iff (pow_ne_zero 3 ht)]
  constructor <;> intro h <;> linear_combination -h

/-- kt³ - t² + 1 = 0 の相異なる3解 x, y, z について，s = y + z とおくと
s(x² - 1) = x，yz = -xs（解と係数の関係）。 -/
theorem vieta {k x y z : ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : k * x ^ 3 - x ^ 2 + 1 = 0) (hy : k * y ^ 3 - y ^ 2 + 1 = 0)
    (hz : k * z ^ 3 - z ^ 2 + 1 = 0) :
    (y + z) * (x ^ 2 - 1) = x ∧ y * z = -x * (y + z) := by
  have hA : k * (y ^ 2 + x * y + x ^ 2) = y + x := by
    have : (y - x) * (k * (y ^ 2 + x * y + x ^ 2) - (y + x)) = 0 := by
      linear_combination hy - hx
    linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy.symm)
  have hB : k * (z ^ 2 + x * z + x ^ 2) = z + x := by
    have : (z - x) * (k * (z ^ 2 + x * z + x ^ 2) - (z + x)) = 0 := by
      linear_combination hz - hx
    linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxz.symm)
  have hC : k * (x + y + z) = 1 := by
    have : (z - y) * (k * (x + y + z) - 1) = 0 := by linear_combination hB - hA
    linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hyz.symm)
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hC
  refine ⟨by linear_combination (-(y + z) - x) * hx + x ^ 3 * hC, ?_⟩
  have : k * (y * z + x * (y + z)) = 0 := by linear_combination x * hC - hA + y * hC
  linear_combination (mul_eq_zero.1 this).resolve_left hk

/-- f(x) を係数とする3次方程式 f(x)t³ - t² + 1 = 0 は t = x を解にもち，s = x/(x² - 1) として
(t - x)(t² - st - xs) で割り切れる。 -/
theorem cubic_factor {x : ℝ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) (t : ℝ) :
    f x * t ^ 3 - t ^ 2 + 1 =
      f x * (t - x) * (t ^ 2 - x / (x ^ 2 - 1) * t - x * (x / (x ^ 2 - 1))) := by
  unfold f
  field_simp
  ring

/-- 解の配置：y + z = s，yz = -xs で x < y < z ならば，t² - st - xs = 0 の判別式 s² + 4xs > 0，
軸 s/2 > x，t = x での値 x² - 2xs > 0。 -/
theorem roots_gt {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hp : y * z = -x * (y + z)) :
    0 < (y + z) ^ 2 + 4 * x * (y + z) ∧ 2 * x < y + z ∧ 0 < x ^ 2 - 2 * x * (y + z) := by
  refine ⟨?_, by linarith, ?_⟩
  · have : (y + z) ^ 2 + 4 * x * (y + z) = (z - y) ^ 2 := by linear_combination 4 * hp
    rw [this]
    exact pow_pos (by linarith) 2
  · have : x ^ 2 - 2 * x * (y + z) = (y - x) * (z - x) := by linear_combination -hp
    rw [this]
    exact mul_pos (by linarith) (by linarith)

/-- 解の配置（逆）：判別式 s² + 4xs > 0，軸 s/2 > x，x² - 2xs > 0 ならば，
t² - st - xs = 0 は x < y < z なる2解 y, z をもつ。 -/
theorem exists_roots_gt {x s : ℝ} (hD : 0 < s ^ 2 + 4 * x * s) (hax : 2 * x < s)
    (hv : 0 < x ^ 2 - 2 * x * s) :
    ∃ y z, x < y ∧ y < z ∧ y + z = s ∧ y * z = -x * s := by
  have hr : 0 < Real.sqrt (s ^ 2 + 4 * x * s) := Real.sqrt_pos.2 hD
  have hr2 := Real.sq_sqrt hD.le
  refine ⟨(s - Real.sqrt (s ^ 2 + 4 * x * s)) / 2, (s + Real.sqrt (s ^ 2 + 4 * x * s)) / 2,
    ?_, by linarith, by ring, by linear_combination -hr2 / 4⟩
  by_contra h
  push Not at h
  nlinarith

/-- s = x/(x² - 1) のとき，判別式 s² + 4xs > 0 ⟺ 4x² > 3。 -/
theorem disc_pos_iff {x : ℝ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) :
    0 < (x / (x ^ 2 - 1)) ^ 2 + 4 * x * (x / (x ^ 2 - 1)) ↔ 3 < 4 * x ^ 2 := by
  have : (x / (x ^ 2 - 1)) ^ 2 + 4 * x * (x / (x ^ 2 - 1)) =
      x ^ 2 * (4 * x ^ 2 - 3) / (x ^ 2 - 1) ^ 2 := by
    field_simp
    ring
  rw [this, div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by positivity),
    sub_pos]

/-- s = x/(x² - 1) のとき，軸の条件 2x < s ⟺ x(x² - 1)(3 - 2x²) > 0。 -/
theorem axis_iff {x : ℝ} (hx1 : x ^ 2 - 1 ≠ 0) :
    2 * x < x / (x ^ 2 - 1) ↔ 0 < x * (x ^ 2 - 1) * (3 - 2 * x ^ 2) := by
  have : x / (x ^ 2 - 1) - 2 * x = x * (x ^ 2 - 1) * (3 - 2 * x ^ 2) / (x ^ 2 - 1) ^ 2 := by
    field_simp
    ring
  rw [← sub_pos, this, div_pos_iff_of_pos_right (by positivity)]

/-- s = x/(x² - 1) のとき，t = x での値 x² - 2xs > 0 ⟺ (x² - 1)(x² - 3) > 0。 -/
theorem value_pos_iff {x : ℝ} (hx : x ≠ 0) (hx1 : x ^ 2 - 1 ≠ 0) :
    0 < x ^ 2 - 2 * x * (x / (x ^ 2 - 1)) ↔ 0 < (x ^ 2 - 1) * (x ^ 2 - 3) := by
  have : x ^ 2 - 2 * x * (x / (x ^ 2 - 1)) =
      x ^ 2 * ((x ^ 2 - 1) * (x ^ 2 - 3)) / (x ^ 2 - 1) ^ 2 := by
    field_simp
    ring
  rw [this, div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by positivity)]

/-- 3つの不等式 4x² > 3，x(x² - 1)(3 - 2x²) > 0，(x² - 1)(x² - 3) > 0 を解くと
x < -√3 または -1 < x < -√3/2。 -/
theorem ineqs_iff (x : ℝ) :
    (3 < 4 * x ^ 2 ∧ 0 < x * (x ^ 2 - 1) * (3 - 2 * x ^ 2) ∧ 0 < (x ^ 2 - 1) * (x ^ 2 - 3)) ↔
      x ∈ Set.Iio (-Real.sqrt 3) ∪ Set.Ioo (-1) (-(Real.sqrt 3 / 2)) := by
  have hr := sqrt_three_pos
  have hr2 := sqrt_three_sq
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases lt_or_ge 3 (x ^ 2) with hx | hx
    · have hx0 : x < 0 := by
        by_contra! hx0
        nlinarith [mul_nonneg hx0 (by nlinarith : (0 : ℝ) ≤ x ^ 2 - 1)]
      left
      nlinarith
    · have hx1 : x ^ 2 < 1 := by
        by_contra! hx1
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x ^ 2 - 1)
          (by linarith : (0 : ℝ) ≤ 3 - x ^ 2)]
      have hx0 : x < 0 := by
        by_contra! hx0
        nlinarith [mul_nonneg hx0 (by nlinarith : (0 : ℝ) ≤ 1 - x ^ 2)]
      right
      constructor <;> nlinarith
  · rintro (hx | ⟨hx1, hx2⟩)
    · have hx3 : 3 < x ^ 2 := by nlinarith
      refine ⟨by linarith, ?_, mul_pos (by linarith) (by linarith)⟩
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        (by linarith)
    · have hx3 : 3 < 4 * x ^ 2 := by nlinarith
      have hx4 : x ^ 2 < 1 := by nlinarith
      refine ⟨hx3, ?_, mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
      exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)

/-- (2) x の取り得る値の範囲は x < -√3，-1 < x < -√3/2。 -/
theorem part2 (a : ℝ) :
    (∃ x y z, Cond x y z ∧ x = a) ↔
      a ∈ Set.Iio (-Real.sqrt 3) ∪ Set.Ioo (-1) (-(Real.sqrt 3 / 2)) := by
  rw [← ineqs_iff]
  constructor
  · rintro ⟨x, y, z, hc, rfl⟩
    obtain ⟨hxy, hyz, hx, hy, hz, h1, h2⟩ := cond_iff.1 hc
    obtain ⟨hs, hp⟩ := vieta (k := f x) hxy.ne hyz.ne (hxy.trans hyz).ne
      ((f_eq_iff hx).1 rfl) ((f_eq_iff hy).1 h1.symm) ((f_eq_iff hz).1 (h1.trans h2).symm)
    have hx1 : x ^ 2 - 1 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hs
      exact hx hs.symm
    have hs' : y + z = x / (x ^ 2 - 1) := eq_div_of_mul_eq hx1 hs
    obtain ⟨hD, hax, hv⟩ := roots_gt hxy hyz hp
    rw [hs'] at hD hax hv
    exact ⟨(disc_pos_iff hx hx1).1 hD, (axis_iff hx1).1 hax, (value_pos_iff hx hx1).1 hv⟩
  · rintro ⟨hD, hax, hv⟩
    have ha : a ≠ 0 := by
      rintro rfl
      norm_num at hD
    have ha1 : a ^ 2 - 1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hv
      exact hv.false
    obtain ⟨y, z, hay, hyz, hs, hp⟩ := exists_roots_gt ((disc_pos_iff ha ha1).2 hD)
      ((axis_iff ha1).2 hax) ((value_pos_iff ha ha1).2 hv)
    have hroot {t : ℝ} (ht : t = y ∨ t = z) : t ≠ 0 ∧ f t = f a := by
      have h : f a * t ^ 3 - t ^ 2 + 1 = 0 := by
        have h0 : (t - y) * (t - z) = 0 := by rcases ht with h | h <;> simp [h]
        rw [← hs] at hp
        rw [cubic_factor ha ha1, ← hs]
        linear_combination f a * (t - a) * (h0 - hp)
      refine ⟨fun h0 ↦ by simp [h0] at h, ?_⟩
      exact (f_eq_iff fun h0 ↦ by simp [h0] at h).2 h
    obtain ⟨hy, hfy⟩ := hroot (Or.inl rfl)
    obtain ⟨hz, hfz⟩ := hroot (Or.inr rfl)
    exact ⟨a, y, z, cond_iff.2 ⟨hay, hyz, ha, hy, hz, hfy.symm, hfy.trans hfz.symm⟩, rfl⟩

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem05
