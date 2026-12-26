module

public import Mathlib
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.IntermediateValue
import NyushiMath.Lib.Limit
import NyushiMath.Lib.Quadratic
import NyushiMath.Lib.Vieta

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

/-- f は奇関数。 -/
theorem f_neg (t : ℝ) : f (-t) = -f t := by
  unfold f
  rw [neg_sq, Odd.neg_pow (by decide), div_neg]

/-- f(-√3) = -2√3/9。 -/
theorem f_neg_sqrt_three : f (-Real.sqrt 3) = -(2 * Real.sqrt 3 / 9) := by
  rw [f_neg, f_sqrt_three]

/-- t³ は t → 0 で 0 に収束する。 -/
theorem tendsto_pow_three (l : Filter ℝ) (hl : l ≤ 𝓝 0) : Tendsto (fun t : ℝ ↦ t ^ 3) l (𝓝 0) :=
  ((continuous_pow 3).tendsto' 0 0 (by simp)).mono_left hl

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
  · -- t → -0 で，分子 t² - 1 → -1 < 0，分母 t³ → -0
    exact NyushiMath.tendsto_div_atTop_of_neg_of_neg (by norm_num)
      (tendsto_sq_sub_one _ nhdsWithin_le_nhds) (tendsto_pow_three _ nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : t < 0) ↦ Odd.pow_neg (by decide) ht)
  · -- t → +0 で，分子 t² - 1 → -1 < 0，分母 t³ → +0
    exact NyushiMath.tendsto_div_atBot_of_neg_of_pos (by norm_num)
      (tendsto_sq_sub_one _ nhdsWithin_le_nhds) (tendsto_pow_three _ nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ pow_pos ht 3)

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

/-- t > 1 で f(t) > 0。 -/
theorem f_pos_of_one_lt {t : ℝ} (ht : 1 < t) : 0 < f t :=
  div_pos (by nlinarith) (pow_pos (by linarith) 3)

/-- t < -1 で f(t) < 0。 -/
theorem f_neg_of_lt_neg_one {t : ℝ} (ht : t < -1) : f t < 0 := by
  have h := f_pos_of_one_lt (by linarith : 1 < -t)
  rw [f_neg] at h
  linarith

/-- t < 0 での f の最小値は f(-√3) = -2√3/9 で，t ≠ -√3 なら f(t) > -2√3/9。 -/
theorem lt_f_of_neg {t : ℝ} (ht : t < 0) (hne : t ≠ -Real.sqrt 3) :
    -(2 * Real.sqrt 3 / 9) < f t := by
  have h3 := sqrt_three_pos
  rw [← f_neg_sqrt_three]
  exact NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Set.Iio 0)
    (strictAntiOn_Iic.mono fun _ h ↦ h.2) (strictMonoOn_Ico.mono fun _ h ↦ ⟨h.2, h.1⟩)
    (Set.mem_Iio.2 (by linarith)) ht hne

/-- -2√3/9 < k < 0 のとき，曲線 u = f(t) と直線 u = k の共有点はちょうど3つで，
t < -√3，-√3 < t < 0，t > 0 に1つずつある。 -/
theorem inter_of_neg {k : ℝ} (hk : -(2 * Real.sqrt 3 / 9) < k) (hk0 : k < 0) :
    ∃ a b c, a < -Real.sqrt 3 ∧ -Real.sqrt 3 < b ∧ b < 0 ∧ 0 < c ∧
      ∀ t, t ≠ 0 ∧ f t = k ↔ t = a ∨ t = b ∨ t = c := by
  have h3 := sqrt_three_pos
  have h31 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hf1 : f 1 = 0 := by simp [f]
  have hf1' : f (-1) = 0 := by simp [f]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hbot, -, hzero⟩ := part1
  rw [← f_neg_sqrt_three] at hk
  -- t ≤ -√3：f(t) → 0（t → -∞）なので，f(l) > k となる l がある。
  obtain ⟨l, hlk, hl⟩ :=
    ((hbot.eventually (lt_mem_nhds hk0)).and (eventually_le_atBot (-Real.sqrt 3))).exists
  obtain ⟨a, ha⟩ := NyushiMath.existsUnique_eq_of_strictAntiOn hl
    (continuousOn_f fun h ↦ by linarith [h.2]) (strictAntiOn_Iic.mono Set.Icc_subset_Iic_self)
    hlk.le hk.le
  -- -√3 ≤ t < 0：f(-√3) < k < 0 = f(-1)。
  obtain ⟨b, hb⟩ := NyushiMath.existsUnique_eq_of_strictMonoOn (by linarith : -Real.sqrt 3 ≤ -1)
    (continuousOn_f fun h ↦ by linarith [h.2])
    (strictMonoOn_Ico.mono (Set.Icc_subset_Ico_right (by norm_num))) hk.le (hf1' ▸ hk0.le)
  -- t > 0：f(t) → -∞（t → +0）なので，f(m) < k となる 0 < m < 1 がある。
  obtain ⟨m, hmk, hm0, hm1⟩ :=
    ((hzero.eventually (eventually_lt_atBot k)).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨c, hc⟩ := NyushiMath.existsUnique_eq_of_strictMonoOn hm1.le
    (continuousOn_f fun h ↦ by linarith [h.1])
    (strictMonoOn_Ioc.mono fun t ht ↦ ⟨hm0.trans_le ht.1, ht.2.trans h31.le⟩) hmk.le
    (hf1 ▸ hk0.le)
  obtain ⟨⟨-, ha1⟩, hfa⟩ := (ha a).2 rfl
  obtain ⟨⟨hb1, hb2⟩, hfb⟩ := (hb b).2 rfl
  obtain ⟨⟨hc1, -⟩, hfc⟩ := (hc c).2 rfl
  have hb0 : b < 0 := by linarith
  have hc0 : 0 < c := hm0.trans_le hc1
  refine ⟨a, b, c, ha1.lt_of_ne ?_, hb1.lt_of_ne' ?_, hb0, hc0, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro rfl
    exact hk.ne hfa
  · rintro rfl
    exact hk.ne hfb
  · rintro ⟨ht0, hft⟩
    rcases ht0.lt_or_gt with ht | ht
    · rcases le_or_gt t (-Real.sqrt 3) with h | h
      · exact Or.inl ((ha t).1
          ⟨⟨(strictAntiOn_Iic.le_iff_ge h hl).1 (hft ▸ hlk.le), h⟩, hft⟩)
      · refine Or.inr (Or.inl ((hb t).1 ⟨⟨h.le, ?_⟩, hft⟩))
        exact (strictMonoOn_Ico.le_iff_le ⟨h.le, ht⟩ ⟨by linarith, by norm_num⟩).1
          (by rw [hft, hf1']; exact hk0.le)
    · have ht1 : t ≤ 1 := by
        by_contra! h
        linarith [f_pos_of_one_lt h]
      refine Or.inr (Or.inr ((hc t).1 ⟨⟨?_, ht1⟩, hft⟩))
      exact (strictMonoOn_Ioc.le_iff_le ⟨hm0, by linarith⟩ ⟨ht, by linarith⟩).1 (hft ▸ hmk.le)
  · rintro (rfl | rfl | rfl)
    · exact ⟨by linarith, hfa⟩
    · exact ⟨hb0.ne, hfb⟩
    · exact ⟨hc0.ne', hfc⟩

/-- 0 < k < 2√3/9 のとき，曲線 u = f(t) と直線 u = k の共有点はちょうど3つで，
t < 0，0 < t < √3，t > √3 に1つずつある（原点に関する対称性から `inter_of_neg` に帰着）。 -/
theorem inter_of_pos {k : ℝ} (hk0 : 0 < k) (hk : k < 2 * Real.sqrt 3 / 9) :
    ∃ a b c, a < 0 ∧ 0 < b ∧ b < Real.sqrt 3 ∧ Real.sqrt 3 < c ∧
      ∀ t, t ≠ 0 ∧ f t = k ↔ t = a ∨ t = b ∨ t = c := by
  obtain ⟨a, b, c, ha, hb, hb0, hc, H⟩ := inter_of_neg (neg_lt_neg hk) (neg_neg_of_pos hk0)
  refine ⟨-c, -b, -a, by linarith, by linarith, by linarith, by linarith, fun t ↦ ?_⟩
  have h := H (-t)
  rw [f_neg, neg_inj, neg_ne_zero] at h
  rw [h, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg]
  tauto

/-- 曲線 u = f(t) と直線 u = k が3点を共有するなら k > -2√3/9（k ≦ -2√3/9 のとき，共有点は
t < 0 には t = -√3 のほかになく，t > 0 にも高々1つしかない）。 -/
theorem lt_of_three {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hy : y ≠ 0)
    (h1 : f x = f y) (h2 : f y = f z) : -(2 * Real.sqrt 3 / 9) < f y := by
  have h3 := sqrt_three_pos
  have h31 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  by_contra! hk
  rcases hy.lt_or_gt with hy | hy
  · have hneg {t : ℝ} (ht : t < 0) (hft : f t = f y) : t = -Real.sqrt 3 := by
      by_contra hne
      linarith [lt_f_of_neg ht hne]
    linarith [hneg (hxy.trans hy) h1, hneg hy rfl]
  · have hpos {t : ℝ} (ht : 0 < t) (hft : f t = f y) : t ∈ Set.Ioc 0 (Real.sqrt 3) := by
      refine ⟨ht, ?_⟩
      by_contra! h
      linarith [f_pos_of_one_lt (h31.trans h)]
    exact hyz.ne (strictMonoOn_Ioc.injOn (hpos hy rfl) (hpos (hy.trans hyz) h2.symm) h2)

/-- 曲線 u = f(t) と直線 u = k が3点を共有するなら -2√3/9 < k < 0 または 0 < k < 2√3/9
（k = 0 のとき，共有点は t = ±1 の2つだけ）。 -/
theorem mem_of_three {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (h1 : f x = f y) (h2 : f y = f z) :
    -(2 * Real.sqrt 3 / 9) < f y ∧ f y < 0 ∨ 0 < f y ∧ f y < 2 * Real.sqrt 3 / 9 := by
  have hlo := lt_of_three hxy hyz hy h1 h2
  have hhi := lt_of_three (neg_lt_neg hyz) (neg_lt_neg hxy) (neg_ne_zero.2 hy)
    (by rw [f_neg, f_neg, h2]) (by rw [f_neg, f_neg, h1])
  rw [f_neg] at hhi
  have h0 : f y ≠ 0 := by
    intro h
    have hone {t : ℝ} (ht : t ≠ 0) (hft : f t = 0) : t = 1 ∨ t = -1 := by
      exact sq_eq_one_iff.1
        (sub_eq_zero.1 ((div_eq_zero_iff.1 hft).resolve_right (pow_ne_zero 3 ht)))
    rcases hone hx (h1.trans h) with hx' | hx' <;> rcases hone hy h with hy' | hy' <;>
      rcases hone hz (h2.symm.trans h) with hz' | hz' <;> linarith
  rcases h0.lt_or_gt with h | h
  · exact Or.inl ⟨hlo, h⟩
  · exact Or.inr ⟨h, by linarith⟩

/-- 3つの共有点の t 座標を a < b < c とすると，x < y < z がどれも共有点の t 座標なら，
x は最小の a。 -/
theorem eq_min_of_three {a b c x y z : ℝ} (hab : a < b) (hbc : b < c) (hxy : x < y)
    (hyz : y < z) (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c)
    (hz : z = a ∨ z = b ∨ z = c) : x = a := by
  rcases hx with hx | hx | hx
  · exact hx
  all_goals rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;> linarith

/-- f(-√3/2) = 2√3/9（f(t) = 2√3/9 は (2t + √3)(t - √3)² = 0 と同値で，t = √3 以外の解が
t = -√3/2）。 -/
theorem f_neg_sqrt_three_div_two : f (-(Real.sqrt 3 / 2)) = 2 * Real.sqrt 3 / 9 := by
  have h3 := sqrt_three_pos
  have h := sqrt_three_sq
  rw [f_neg]
  unfold f
  rw [← neg_div, div_eq_iff (by positivity)]
  linear_combination (-(Real.sqrt 3 ^ 2 + 3) / 36 - 1 / 4) * h

/-- t < 0 で 0 < f(t) < 2√3/9 となるのは -1 < t < -√3/2 のとき。 -/
theorem f_mem_iff_of_neg {t : ℝ} (ht : t < 0) :
    0 < f t ∧ f t < 2 * Real.sqrt 3 / 9 ↔ -1 < t ∧ t < -(Real.sqrt 3 / 2) := by
  have h3 := sqrt_three_pos
  have h31 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hf1 : f (-1) = 0 := by simp [f]
  have key (h : -Real.sqrt 3 ≤ t) :
      0 < f t ∧ f t < 2 * Real.sqrt 3 / 9 ↔ -1 < t ∧ t < -(Real.sqrt 3 / 2) := by
    rw [← hf1, ← f_neg_sqrt_three_div_two,
      strictMonoOn_Ico.lt_iff_lt ⟨by linarith, by norm_num⟩ ⟨h, ht⟩,
      strictMonoOn_Ico.lt_iff_lt ⟨h, ht⟩ ⟨by linarith, by linarith⟩]
  rcases le_or_gt (-Real.sqrt 3) t with h | h
  · exact key h
  · exact ⟨fun h' ↦ by linarith [h'.1, f_neg_of_lt_neg_one (by linarith : t < -1)],
      fun h' ↦ by linarith [h'.1]⟩

/-- (2) x の取り得る値の範囲は x < -√3，-1 < x < -√3/2。 -/
theorem part2 (a : ℝ) :
    (∃ x y z, Cond x y z ∧ x = a) ↔
      a ∈ Set.Iio (-Real.sqrt 3) ∪ Set.Ioo (-1) (-(Real.sqrt 3 / 2)) := by
  constructor
  · rintro ⟨x, y, z, hc, rfl⟩
    obtain ⟨hxy, hyz, hx, hy, hz, h1, h2⟩ := cond_iff.1 hc
    rcases mem_of_three hxy hyz hx hy hz h1 h2 with ⟨hk, hk'⟩ | ⟨hk, hk'⟩
    · obtain ⟨a, b, c, ha, hb, hb0, hc0, H⟩ := inter_of_neg hk hk'
      have hxa : x = a := eq_min_of_three (ha.trans hb) (hb0.trans hc0) hxy hyz
        ((H x).1 ⟨hx, h1⟩) ((H y).1 ⟨hy, rfl⟩) ((H z).1 ⟨hz, h2.symm⟩)
      exact Or.inl (hxa ▸ ha)
    · obtain ⟨a, b, c, ha, hb, hb3, hc3, H⟩ := inter_of_pos hk hk'
      have hxa : x = a := eq_min_of_three (ha.trans hb) (hb3.trans hc3) hxy hyz
        ((H x).1 ⟨hx, h1⟩) ((H y).1 ⟨hy, rfl⟩) ((H z).1 ⟨hz, h2.symm⟩)
      rw [← h1] at hk hk'
      exact Or.inr ((f_mem_iff_of_neg (hxa ▸ ha)).1 ⟨hk, hk'⟩)
  · have h3 := sqrt_three_pos
    have h31 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rintro (ha | ha)
    · rw [Set.mem_Iio] at ha
      have ha0 : a < 0 := by linarith
      obtain ⟨a', b, c, -, hb, hb0, hc0, H⟩ :=
        inter_of_neg (lt_f_of_neg ha0 ha.ne) (f_neg_of_lt_neg_one (by linarith))
      obtain ⟨hb', hfb⟩ := (H b).2 (by simp)
      obtain ⟨hc', hfc⟩ := (H c).2 (by simp)
      exact ⟨a, b, c, cond_iff.2 ⟨ha.trans hb, hb0.trans hc0, ha0.ne, hb', hc', hfb.symm,
        hfb.trans hfc.symm⟩, rfl⟩
    · have ha0 : a < 0 := by linarith [ha.2]
      obtain ⟨hk, hk'⟩ := (f_mem_iff_of_neg ha0).2 ha
      obtain ⟨a', b, c, -, hb, hb3, hc3, H⟩ := inter_of_pos hk hk'
      obtain ⟨hb', hfb⟩ := (H b).2 (by simp)
      obtain ⟨hc', hfc⟩ := (H c).2 (by simp)
      exact ⟨a, b, c, cond_iff.2 ⟨ha0.trans hb, hb3.trans hc3, ha0.ne, hb', hc', hfb.symm,
        hfb.trans hfc.symm⟩, rfl⟩

namespace Alt.RootLocation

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
  -- k = 0 なら -t² + 1 = 0 の解は ±1 の2つだけで，相異なる3解はない。
  have hk : k ≠ 0 := by
    rintro rfl
    have hxy' : x + y = 0 := by
      have : (x - y) * (x + y) = 0 := by linear_combination hy - hx
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
    have hxz' : x + z = 0 := by
      have : (x - z) * (x + z) = 0 := by linear_combination hz - hx
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxz)
    exact hyz (by linear_combination hxy' - hxz')
  obtain ⟨h1, h2, -⟩ := NyushiMath.vieta_cubic (b := -1) (c := 0) (d := 1) hk hxy hyz hxz.symm
    (by linear_combination hx) (by linear_combination hy) (by linear_combination hz)
  -- x + y + z = 1/k，xy + yz + zx = 0。
  have hC : k * (x + y + z) = 1 := by
    rw [h1, neg_neg]
    field_simp
  rw [zero_div] at h2
  exact ⟨by linear_combination (-(y + z) - x) * hx + x ^ 3 * hC, by linear_combination h2⟩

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
  -- y，z は t² - (y + z)t - x(y + z) = 0 の x より大きい相異なる2解。
  obtain ⟨hD, hax, hv⟩ := (NyushiMath.exists_lt_quadratic_eq_zero_gt_iff (a := 1) (b := -(y + z))
    (c := -x * (y + z)) (k := x) one_pos).1
      ⟨y, z, hxy, hyz, by linear_combination -hp, by linear_combination -hp⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- 解の配置（逆）：判別式 s² + 4xs > 0，軸 s/2 > x，x² - 2xs > 0 ならば，
t² - st - xs = 0 は x < y < z なる2解 y, z をもつ。 -/
theorem exists_roots_gt {x s : ℝ} (hD : 0 < s ^ 2 + 4 * x * s) (hax : 2 * x < s)
    (hv : 0 < x ^ 2 - 2 * x * s) :
    ∃ y z, x < y ∧ y < z ∧ y + z = s ∧ y * z = -x * s := by
  obtain ⟨y, z, hxy, hyz, hy, hz⟩ := (NyushiMath.exists_lt_quadratic_eq_zero_gt_iff (a := 1)
    (b := -s) (c := -x * s) (k := x) one_pos).2 ⟨by linarith, by linarith, by linarith⟩
  -- 2式の差から (y - z)(y + z - s) = 0 で y + z = s，これと y² - sy - xs = 0 から yz = -xs。
  have hs : y + z = s := by
    have h : (y - z) * (y + z - s) = 0 := by linear_combination hy - hz
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hyz.ne)
  exact ⟨y, z, hxy, hyz, hs, by linear_combination y * hs - hy⟩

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

/-- (2) 別解（2次方程式の解の配置）：x の取り得る値の範囲は x < -√3，-1 < x < -√3/2。 -/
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

end Alt.RootLocation

namespace Alt.Reciprocal

/-- t = 1/u（u ≠ 0）とおくと f(t) = u - u³。 -/
theorem f_inv {u : ℝ} (hu : u ≠ 0) : f u⁻¹ = u - u ^ 3 := by
  unfold f
  field_simp

/-- x, y, z の逆数 p, q, r は u³ - u + k = 0（k は共通の値 f(x) = f(y) = f(z)）の相異なる3解なので，
解と係数の関係より p + q + r = 0，qr = p² - 1。 -/
theorem vieta_inv {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h1 : f x = f y) (h2 : f y = f z) :
    x⁻¹ + y⁻¹ + z⁻¹ = 0 ∧ y⁻¹ * z⁻¹ = x⁻¹ ^ 2 - 1 := by
  have hx := f_inv (inv_ne_zero hx)
  have hy := f_inv (inv_ne_zero hy)
  have hz := f_inv (inv_ne_zero hz)
  rw [inv_inv] at hx hy hz
  obtain ⟨h, h', -⟩ := NyushiMath.vieta_cubic (a := 1) (b := 0) (c := -1) (d := f y) one_ne_zero
    (inv_injective.ne hxy.ne) (inv_injective.ne hyz.ne) (inv_injective.ne (hxy.trans hyz).ne')
    (by linear_combination hx - h1) (by linear_combination hy) (by linear_combination hz + h2)
  rw [neg_zero, zero_div] at h
  exact ⟨h, by linear_combination h' - x⁻¹ * h⟩

/-- 逆に，p = 1/x と q が q² + pq + p² - 1 = 0 を満たせば，f(1/q) = q - q³ = p - p³ = f(x)。 -/
theorem f_inv_eq {x q : ℝ} (hx : x ≠ 0) (hq0 : q ≠ 0)
    (hq : q ^ 2 + x⁻¹ * q + x⁻¹ ^ 2 - 1 = 0) : f q⁻¹ = f x := by
  have h := f_inv (inv_ne_zero hx)
  rw [inv_inv] at h
  rw [f_inv hq0, h]
  linear_combination (x⁻¹ - q) * hq

/-- 和 0，積 qr = p² - 1 の q, r は s² + ps + p² - 1 = 0 の2解で，異なる2実解をもつ条件は
（判別式）= 4 - 3p² > 0。 -/
theorem exists_roots_iff (p : ℝ) :
    (∃ q r, q < r ∧ p + q + r = 0 ∧ q * r = p ^ 2 - 1) ↔ p ^ 2 < 4 / 3 := by
  constructor
  · rintro ⟨q, r, hqr, hs, hp⟩
    obtain rfl : p = -q - r := by linarith
    nlinarith [mul_pos (sub_pos.2 hqr) (sub_pos.2 hqr)]
  · intro h
    obtain ⟨q, r, hne, hq, hr⟩ := (NyushiMath.exists_ne_quadratic_eq_zero_iff (a := 1) (b := p)
      (c := p ^ 2 - 1) one_ne_zero).2 (by linarith)
    obtain ⟨hs, hp⟩ := NyushiMath.vieta_quadratic one_ne_zero hne hq hr
    rw [div_one] at hs hp
    rcases hne.lt_or_gt with hlt | hlt
    · exact ⟨q, r, hlt, by linarith, hp⟩
    · exact ⟨r, q, hlt, by linarith, by linarith⟩

/-- p² < 1 のとき，q < 0 < r（積 p² - 1 < 0）で，1/p < 1/q，すなわち q < p となるのは，
s² + ps + p² - 1 の s = p での値 (p - q)(p - r) = 3p² - 1 が負のとき。 -/
theorem lt_iff_of_neg {p q r : ℝ} (hp : p < 0) (hr : 0 < r) (hs : p + q + r = 0)
    (hqr : q * r = p ^ 2 - 1) : q < p ↔ p ^ 2 < 1 / 3 := by
  have h : (p - q) * (p - r) = 3 * p ^ 2 - 1 := by linear_combination -p * hs + hqr
  have hpr : p - r < 0 := sub_neg.2 (hp.trans hr)
  constructor
  · intro hq
    linarith [mul_neg_of_pos_of_neg (sub_pos.2 hq) hpr]
  · intro hp3
    exact sub_pos.1 (pos_of_mul_neg_left (by linarith) hpr.le)

/-- x < 0，p = 1/x について，p² < 1/3 は x < -√3，1 < p² < 4/3 は -1 < x < -√3/2 と同値。 -/
theorem inv_sq_iff {x : ℝ} (hx : x < 0) :
    (x⁻¹ ^ 2 < 1 / 3 ∨ 1 < x⁻¹ ^ 2 ∧ x⁻¹ ^ 2 < 4 / 3) ↔
      x ∈ Set.Iio (-Real.sqrt 3) ∪ Set.Ioo (-1) (-(Real.sqrt 3 / 2)) := by
  have hr := sqrt_three_pos
  have hr2 := sqrt_three_sq
  have hx2 : 0 < x ^ 2 := sq_pos_of_neg hx
  rw [inv_pow, inv_lt_comm₀ hx2 (by norm_num), inv_lt_comm₀ hx2 (by norm_num),
    one_lt_inv₀ hx2]
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioo]
  refine or_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · norm_num at h
    nlinarith
  · norm_num
    nlinarith
  · nlinarith [h.1]
  · have := h.2
    norm_num at this
    nlinarith
  · nlinarith [h.1, h.2]
  · norm_num
    nlinarith [h.2]

/-- (2) 別解（逆数の置き換え）：x の取り得る値の範囲は x < -√3，-1 < x < -√3/2。 -/
theorem part2 (a : ℝ) :
    (∃ x y z, Cond x y z ∧ x = a) ↔
      a ∈ Set.Iio (-Real.sqrt 3) ∪ Set.Ioo (-1) (-(Real.sqrt 3 / 2)) := by
  constructor
  · rintro ⟨x, y, z, hc, rfl⟩
    obtain ⟨hxy, hyz, hx, hy, hz, h1, h2⟩ := cond_iff.1 hc
    obtain ⟨hs, hp⟩ := vieta_inv hxy hyz hx hy hz h1 h2
    -- 和が 0 なので3つは同符号でなく，最小の x は負
    have hx0 : x < 0 := by
      by_contra! h
      have hx' := h.lt_of_ne' hx
      have : 0 < x⁻¹ + y⁻¹ + z⁻¹ := by
        have := hx'.trans hxy
        have := this.trans hyz
        positivity
      linarith
    refine (inv_sq_iff hx0).1 ?_
    rcases lt_or_gt_of_ne (mul_ne_zero (inv_ne_zero hy) (inv_ne_zero hz)) with hneg | hpos
    · -- qr < 0 のとき，y < z より y < 0 < z で，x < y より 1/y < 1/x
      have hyz' : y < 0 ∧ 0 < z := by
        rcases mul_neg_iff.1 hneg with ⟨h, h'⟩ | ⟨h, h'⟩
        · linarith [inv_pos.1 h, inv_lt_zero.1 h']
        · exact ⟨inv_lt_zero.1 h, inv_pos.1 h'⟩
      exact Or.inl ((lt_iff_of_neg (inv_lt_zero.2 hx0) (inv_pos.2 hyz'.2) hs hp).1
        ((inv_lt_inv_of_neg hyz'.1 hx0).2 hxy))
    · -- qr > 0 のとき，1 < p² で，q, r は異なる2実解
      refine Or.inr ⟨by linarith, (exists_roots_iff _).1 ?_⟩
      rcases (inv_injective.ne hyz.ne).lt_or_gt with h | h
      · exact ⟨_, _, h, hs, hp⟩
      · exact ⟨_, _, h, by linarith, by linarith⟩
  · intro ha
    have h3 := sqrt_three_pos
    have ha0 : a < 0 := by
      rcases ha with ha | ha
      · exact lt_trans ha (by linarith)
      · linarith [ha.2]
    have hp0 : a⁻¹ < 0 := inv_lt_zero.2 ha0
    have hD : a⁻¹ ^ 2 < 4 / 3 := by
      rcases (inv_sq_iff ha0).2 ha with h | h
      · linarith
      · exact h.2
    obtain ⟨q, r, hqr, hs, hp⟩ := (exists_roots_iff _).2 hD
    have hfq (hq0 : q ≠ 0) : f q⁻¹ = f a := f_inv_eq ha0.ne hq0 (by linear_combination q * hs - hp)
    have hfr (hr0 : r ≠ 0) : f r⁻¹ = f a := f_inv_eq ha0.ne hr0 (by linear_combination r * hs - hp)
    rcases (inv_sq_iff ha0).2 ha with h | h
    · -- p² < 1/3 のとき，q < p < 0 < r より a < 1/q < 0 < 1/r
      have hr : 0 < r := by nlinarith
      have hqp := (lt_iff_of_neg hp0 hr hs hp).2 h
      have hq : q < 0 := hqp.trans hp0
      have haq : a < q⁻¹ := by rwa [lt_inv_of_neg ha0 hq]
      exact ⟨a, q⁻¹, r⁻¹, cond_iff.2 ⟨haq, (inv_lt_zero.2 hq).trans (inv_pos.2 hr), ha0.ne,
        inv_ne_zero hq.ne, inv_ne_zero hr.ne', (hfq hq.ne).symm,
        (hfq hq.ne).trans (hfr hr.ne').symm⟩, rfl⟩
    · -- 1 < p² < 4/3 のとき，積 p² - 1 > 0，和 -p > 0 より 0 < q < r で，a < 0 < 1/r < 1/q
      have hr : 0 < r := by linarith
      have hq : 0 < q := pos_of_mul_pos_left (by linarith) hr.le
      exact ⟨a, r⁻¹, q⁻¹, cond_iff.2 ⟨ha0.trans (inv_pos.2 hr), (inv_lt_inv₀ hr hq).2 hqr, ha0.ne,
        inv_ne_zero hr.ne', inv_ne_zero hq.ne', (hfr hr.ne').symm,
        (hfr hr.ne').trans (hfq hq.ne').symm⟩, rfl⟩

end Alt.Reciprocal

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem05
