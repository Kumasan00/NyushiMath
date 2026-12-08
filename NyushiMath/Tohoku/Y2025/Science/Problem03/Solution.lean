module

public import Mathlib

/-!
# 東北大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem03

open Set

/-- 関数 f(x) = x⁴ + (4a/3)x³ + (a + 2)x²。 -/
noncomputable def f (a x : ℝ) : ℝ := x ^ 4 + 4 * a / 3 * x ^ 3 + (a + 2) * x ^ 2

open Filter Topology

/-- f'(x) = 2x(2x² + 2ax + a + 2)。 -/
theorem hasDerivAt_f (a x : ℝ) :
    HasDerivAt (f a) (2 * x * (2 * x ^ 2 + 2 * a * x + a + 2)) x := by
  have := ((hasDerivAt_pow 4 x).add ((hasDerivAt_pow 3 x).const_mul (4 * a / 3))).add
    ((hasDerivAt_pow 2 x).const_mul (a + 2))
  convert this using 1
  · funext y
    simp only [f, Pi.add_apply]
  · norm_num
    ring

/-- f は微分可能。 -/
theorem differentiable_f (a : ℝ) : Differentiable ℝ (f a) :=
  fun x ↦ (hasDerivAt_f a x).differentiableAt

/-- f'(x) = 2x(2x² + 2ax + a + 2)（`deriv` の形）。 -/
theorem deriv_f (a x : ℝ) : deriv (f a) x = 2 * x * (2 * x ^ 2 + 2 * a * x + a + 2) :=
  (hasDerivAt_f a x).deriv

/-- x₀ の右側で導関数が正ならば，F は x₀ で極大値をとらない。 -/
theorem not_isLocalMax_of_deriv_pos_right {F : ℝ → ℝ} {x₀ : ℝ} (hF : Differentiable ℝ F)
    (h : ∀ᶠ x in 𝓝[>] x₀, 0 < deriv F x) : ¬IsLocalMax F x₀ := by
  intro hmax
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hmono : StrictMonoOn F (Icc x₀ u) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hF.continuous.continuousOn
      (by rw [interior_Icc]; exact fun x hx ↦ hsub hx)
  obtain ⟨x, hx, hxI⟩ :=
    ((hmax.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hu)).exists
  exact (hmono ⟨le_rfl, le_of_lt hu⟩ ⟨hxI.1.le, hxI.2.le⟩ hxI.1).not_ge hx

/-- x₀ の左側で導関数が負ならば，F は x₀ で極大値をとらない。 -/
theorem not_isLocalMax_of_deriv_neg_left {F : ℝ → ℝ} {x₀ : ℝ} (hF : Differentiable ℝ F)
    (h : ∀ᶠ x in 𝓝[<] x₀, deriv F x < 0) : ¬IsLocalMax F x₀ := by
  intro hmax
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
  have hanti : StrictAntiOn F (Icc l x₀) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hF.continuous.continuousOn
      (by rw [interior_Icc]; exact fun x hx ↦ hsub hx)
  obtain ⟨x, hx, hxI⟩ :=
    ((hmax.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hl)).exists
  exact (hanti ⟨hxI.1.le, hxI.2.le⟩ ⟨le_of_lt hl, le_rfl⟩ hxI.2).not_ge hx

/-- x₀ の右側の近くでは x ≠ r。 -/
theorem eventually_ne_nhdsGT (x₀ r : ℝ) : ∀ᶠ x in 𝓝[>] x₀, x ≠ r := by
  rcases eq_or_ne x₀ r with rfl | h
  · filter_upwards [self_mem_nhdsWithin] with x hx using ne_of_gt hx
  · exact nhdsWithin_le_nhds (eventually_ne_nhds h)

/-- x₀ の左側の近くでは x ≠ r。 -/
theorem eventually_ne_nhdsLT (x₀ r : ℝ) : ∀ᶠ x in 𝓝[<] x₀, x ≠ r := by
  rcases eq_or_ne x₀ r with rfl | h
  · filter_upwards [self_mem_nhdsWithin] with x hx using ne_of_lt hx
  · exact nhdsWithin_le_nhds (eventually_ne_nhds h)

/-- (ア) 判別式について a² - 2a - 4 ≤ 0 のとき，2x² + 2ax + a + 2 は x ≠ -a/2 で正。 -/
theorem g_pos_of_disc_nonpos {a x : ℝ} (hD : a ^ 2 - 2 * a - 4 ≤ 0) (hx : x ≠ -a / 2) :
    0 < 2 * x ^ 2 + 2 * a * x + a + 2 := by
  have : 0 < (x + a / 2) ^ 2 := by
    have : x + a / 2 ≠ 0 := fun h ↦ hx (by linarith)
    positivity
  nlinarith

/-- (ア) a² - 2a - 4 ≤ 0 のとき，f'(x) の符号は x = 0 の前後で負から正に変わるだけなので，
f は極大値をとらない。 -/
theorem not_isLocalMax_of_disc_nonpos {a : ℝ} (hD : a ^ 2 - 2 * a - 4 ≤ 0) (x₀ : ℝ) :
    ¬IsLocalMax (f a) x₀ := by
  rcases le_or_gt 0 x₀ with h0 | h0
  · apply not_isLocalMax_of_deriv_pos_right (differentiable_f a)
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsGT x₀ (-a / 2)] with x hx hxr
    rw [deriv_f]
    have := g_pos_of_disc_nonpos hD hxr
    have : (0 : ℝ) < x := lt_of_le_of_lt h0 hx
    positivity
  · apply not_isLocalMax_of_deriv_neg_left (differentiable_f a)
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsLT x₀ (-a / 2)] with x hx hxr
    rw [deriv_f]
    have := g_pos_of_disc_nonpos hD hxr
    have : x < 0 := lt_trans hx h0
    nlinarith

/-- (イ) a = -2 のとき，f'(x) = 4x²(x - 2)。 -/
theorem deriv_f_neg_two (x : ℝ) : deriv (f (-2)) x = 4 * x ^ 2 * (x - 2) := by
  rw [deriv_f]
  ring

/-- (イ) a = -2 のとき，f'(x) の符号は x = 2 の前後で負から正に変わるだけなので，
f は極大値をとらない。 -/
theorem not_isLocalMax_neg_two (x₀ : ℝ) : ¬IsLocalMax (f (-2)) x₀ := by
  rcases le_or_gt 2 x₀ with h2 | h2
  · apply not_isLocalMax_of_deriv_pos_right (differentiable_f _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [deriv_f_neg_two]
    have : (2 : ℝ) < x := lt_of_le_of_lt h2 hx
    have : (0 : ℝ) < x := by linarith
    positivity
  · apply not_isLocalMax_of_deriv_neg_left (differentiable_f _)
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsLT x₀ 0] with x hx hx0
    rw [deriv_f_neg_two]
    have : x < 2 := lt_trans hx h2
    have : 0 < x ^ 2 := by positivity
    nlinarith

/-- (ウ) a² - 2a - 4 > 0 のとき，2x² + 2ax + a + 2 = 0 は異なる2つの実数解 α < β をもち，
αβ = (a + 2)/2，f'(x) = 4x(x - α)(x - β)。 -/
theorem exists_roots {a : ℝ} (hD : 0 < a ^ 2 - 2 * a - 4) :
    ∃ α β, α < β ∧ α * β = (a + 2) / 2 ∧ ∀ x, deriv (f a) x = 4 * x * (x - α) * (x - β) := by
  set s := √(a ^ 2 - 2 * a - 4)
  have hs : s ^ 2 = a ^ 2 - 2 * a - 4 := Real.sq_sqrt hD.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hD
  refine ⟨(-a - s) / 2, (-a + s) / 2, by linarith, by linear_combination -hs / 4, fun x ↦ ?_⟩
  rw [deriv_f]
  linear_combination x * hs

/-- (ウ) f'(x) = 4(x - α)(x - β)(x - γ)，α < β < γ のとき，増減表より f は x = β で極大。 -/
theorem isLocalMax_of_three_roots {a α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (h : ∀ x, deriv (f a) x = 4 * (x - α) * (x - β) * (x - γ)) : IsLocalMax (f a) β := by
  apply isLocalMax_of_deriv_Ioo hαβ hβγ (differentiable_f a).continuous.continuousAt
    (differentiable_f a).differentiableOn (differentiable_f a).differentiableOn
  · intro x hx
    rw [h]
    have h1 : 0 < x - α := by linarith [hx.1]
    have h2 : x - β < 0 := by linarith [hx.2]
    have h3 : x - γ < 0 := by linarith [hx.2]
    have := mul_pos h1 (mul_pos_of_neg_of_neg h2 h3)
    nlinarith
  · intro x hx
    rw [h]
    have h1 : 0 < x - α := by linarith [hx.1]
    have h2 : 0 < x - β := by linarith [hx.1]
    have h3 : x - γ < 0 := by linarith [hx.2]
    have := mul_pos h1 h2
    nlinarith

/-- (ウ) a² - 2a - 4 > 0，a ≠ -2 のとき，f'(x) = 0 は異なる3つの実数解をもち，
小さい方から2番目の解で f は極大値をとる。 -/
theorem exists_isLocalMax {a : ℝ} (hD : 0 < a ^ 2 - 2 * a - 4) (ha : a ≠ -2) :
    ∃ x₀, IsLocalMax (f a) x₀ := by
  obtain ⟨α, β, hαβ, hprod, hderiv⟩ := exists_roots hD
  have hα : α ≠ 0 := by
    rintro rfl
    exact ha (by linarith)
  have hβ : β ≠ 0 := by
    rintro rfl
    exact ha (by linarith)
  rcases lt_or_gt_of_ne hα with hα | hα
  · rcases lt_or_gt_of_ne hβ with hβ | hβ
    · exact ⟨β, isLocalMax_of_three_roots hαβ hβ fun x ↦ by rw [hderiv]; ring⟩
    · exact ⟨0, isLocalMax_of_three_roots hα hβ fun x ↦ by rw [hderiv]; ring⟩
  · exact ⟨α, isLocalMax_of_three_roots hα hαβ fun x ↦ by rw [hderiv]; ring⟩

/-- 答えの範囲は，a ≠ -2 かつ a² - 2a - 4 > 0 と同値。 -/
theorem mem_iff (a : ℝ) :
    a ∈ Iio (-2) ∪ Ioo (-2) (1 - √5) ∪ Ioi (1 + √5) ↔ a ≠ -2 ∧ 0 < a ^ 2 - 2 * a - 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have h5'' : 0 < √5 := by positivity
  have hfac : a ^ 2 - 2 * a - 4 = (a - (1 - √5)) * (a - (1 + √5)) := by
    linear_combination h5
  simp only [mem_union, mem_Iio, mem_Ioo, mem_Ioi, hfac]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | h)
    · exact ⟨by linarith, mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    · exact ⟨by linarith, mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    · exact ⟨by linarith, mul_pos (by linarith) (by linarith)⟩
  · rintro ⟨hne, hpos⟩
    rcases lt_or_ge a (1 - √5) with h | h
    · rcases lt_or_gt_of_ne hne with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr ⟨h', h⟩)
    · refine Or.inr (lt_of_not_ge fun h' ↦ ?_)
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-- (1) f(x) が極大値をもつような a の範囲は a < -2，-2 < a < 1 - √5，1 + √5 < a。 -/
theorem part1 (a : ℝ) :
    (∃ x₀, IsLocalMax (f a) x₀) ↔ a ∈ Iio (-2) ∪ Ioo (-2) (1 - √5) ∪ Ioi (1 + √5) := by
  rw [mem_iff]
  constructor
  · rintro ⟨x₀, h⟩
    refine ⟨fun ha ↦ ?_, lt_of_not_ge fun hD ↦ not_isLocalMax_of_disc_nonpos hD x₀ h⟩
    subst ha
    exact not_isLocalMax_neg_two x₀ h
  · rintro ⟨ha, hD⟩
    exact exists_isLocalMax hD ha

/-- (2) f(x) が x = 0 で極大値をもつような a の範囲は a < -2。 -/
theorem part2 (a : ℝ) : IsLocalMax (f a) 0 ↔ a ∈ Iio (-2) := by
  rw [mem_Iio]
  constructor
  · intro h
    have hD : 0 < a ^ 2 - 2 * a - 4 :=
      lt_of_not_ge fun hD ↦ not_isLocalMax_of_disc_nonpos hD 0 h
    obtain ⟨α, β, hαβ, hprod, hderiv⟩ := exists_roots hD
    have hα : α < 0 := by
      by_contra! hα
      refine not_isLocalMax_of_deriv_neg_left (differentiable_f a) ?_ h
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      rw [hderiv]
      have := mul_pos_of_neg_of_neg (by linarith : x - α < 0) (by linarith : x - β < 0)
      nlinarith
    have hβ : 0 < β := by
      by_contra! hβ
      refine not_isLocalMax_of_deriv_pos_right (differentiable_f a) ?_ h
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [hderiv]
      have := mul_pos (by linarith : 0 < x - α) (by linarith : 0 < x - β)
      nlinarith [mul_pos hx this]
    nlinarith [mul_neg_of_neg_of_pos hα hβ]
  · intro ha
    have hD : 0 < a ^ 2 - 2 * a - 4 := by nlinarith
    obtain ⟨α, β, hαβ, hprod, hderiv⟩ := exists_roots hD
    have hneg : α * β < 0 := by rw [hprod]; linarith
    have hα : α < 0 := by
      by_contra! hα
      nlinarith [mul_nonneg hα (by linarith : 0 ≤ β)]
    have hβ : 0 < β := by
      by_contra! hβ
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : α ≤ 0) hβ]
    exact isLocalMax_of_three_roots hα hβ fun x ↦ by rw [hderiv]; ring

namespace Alt.SignChange

/-- g(x) = 2x² + 2ax + a + 2 とおく。a < -2 のとき，g(0) = a + 2 < 0 なので，x = 0 の近くで
g(x) < 0。 -/
theorem eventually_g_neg {a : ℝ} (ha : a < -2) :
    ∀ᶠ x in 𝓝 0, 2 * x ^ 2 + 2 * a * x + a + 2 < 0 := by
  have hc : Continuous fun x : ℝ ↦ 2 * x ^ 2 + 2 * a * x + a + 2 := by fun_prop
  exact (hc.tendsto 0).eventually_lt_const (by norm_num; linarith)

/-- a > -2 のとき，g(0) = a + 2 > 0 なので，x = 0 の近くで 2x² + 2ax + a + 2 > 0。 -/
theorem eventually_g_pos {a : ℝ} (ha : -2 < a) :
    ∀ᶠ x in 𝓝 0, 0 < 2 * x ^ 2 + 2 * a * x + a + 2 := by
  have hc : Continuous fun x : ℝ ↦ 2 * x ^ 2 + 2 * a * x + a + 2 := by fun_prop
  exact (hc.tendsto 0).eventually_const_lt (by norm_num; linarith)

/-- a < -2 のとき，f'(x) = 2x·g(x) の符号は x = 0 の前後で正から負に変わるので，
f は x = 0 で極大。 -/
theorem isLocalMax_zero {a : ℝ} (ha : a < -2) : IsLocalMax (f a) 0 := by
  apply isLocalMax_of_deriv (differentiable_f a).continuous.continuousAt
    (Eventually.of_forall fun x ↦ (differentiable_f a) x)
  · filter_upwards [nhdsWithin_le_nhds (eventually_g_neg ha), self_mem_nhdsWithin]
      with x hg (hx : x < 0)
    rw [deriv_f]
    nlinarith [mul_pos_of_neg_of_neg hx hg]
  · filter_upwards [nhdsWithin_le_nhds (eventually_g_neg ha), self_mem_nhdsWithin]
      with x hg (hx : 0 < x)
    rw [deriv_f]
    nlinarith [mul_neg_of_pos_of_neg hx hg]

/-- a > -2 のとき，x = 0 の左側で f'(x) = 2x·g(x) < 0 なので，f は x = 0 で極大値をとらない。 -/
theorem not_isLocalMax_zero {a : ℝ} (ha : -2 < a) : ¬IsLocalMax (f a) 0 := by
  apply not_isLocalMax_of_deriv_neg_left (differentiable_f a)
  filter_upwards [nhdsWithin_le_nhds (eventually_g_pos ha), self_mem_nhdsWithin]
    with x hg (hx : x < 0)
  rw [deriv_f]
  nlinarith [mul_neg_of_neg_of_pos hx hg]

/-- (2) 別解（x = 0 の前後での f' の符号変化）：f(x) が x = 0 で極大値をもつような a の範囲は
a < -2。 -/
theorem part2 (a : ℝ) : IsLocalMax (f a) 0 ↔ a ∈ Iio (-2) := by
  rw [mem_Iio]
  refine ⟨fun h ↦ ?_, isLocalMax_zero⟩
  rcases lt_trichotomy a (-2) with ha | rfl | ha
  · exact ha
  · exact absurd h (not_isLocalMax_neg_two 0)
  · exact absurd h (not_isLocalMax_zero ha)

end Alt.SignChange

namespace Alt.SecondDerivative

/-- f''(x) = 12x² + 8ax + 2(a + 2)。 -/
theorem hasDerivAt_deriv_f (a x : ℝ) :
    HasDerivAt (deriv (f a)) (12 * x ^ 2 + 8 * a * x + 2 * (a + 2)) x := by
  have hd : deriv (f a) = fun x ↦ 4 * x ^ 3 + 4 * a * x ^ 2 + 2 * (a + 2) * x := by
    funext x
    rw [deriv_f]
    ring
  rw [hd]
  have := (((hasDerivAt_pow 3 x).const_mul 4).add ((hasDerivAt_pow 2 x).const_mul (4 * a))).add
    ((hasDerivAt_id x).const_mul (2 * (a + 2)))
  convert this using 1
  · funext y
    simp only [Pi.add_apply, id]
  · norm_num
    ring

/-- f'(0) = 0。 -/
theorem deriv_f_zero (a : ℝ) : deriv (f a) 0 = 0 := by
  rw [deriv_f]
  ring

/-- f''(0) = 2(a + 2)。 -/
theorem deriv_deriv_f_zero (a : ℝ) : deriv (deriv (f a)) 0 = 2 * (a + 2) := by
  rw [(hasDerivAt_deriv_f a 0).deriv]
  ring

/-- a > -2 のとき，f'(0) = 0，f''(0) > 0 より x = 0 の左側で f'(x) < 0 なので，
f は x = 0 で極大値をとらない。 -/
theorem not_isLocalMax_zero {a : ℝ} (ha : -2 < a) : ¬IsLocalMax (f a) 0 := by
  have hpos : deriv (deriv (f a)) 0 > 0 := by
    rw [deriv_deriv_f_zero]
    linarith
  refine not_isLocalMax_of_deriv_neg_left (differentiable_f a) (deriv_neg_left_of_sign_deriv ?_)
  exact nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos (deriv_f_zero a))

/-- (2) 別解（第2次導関数）：f(x) が x = 0 で極大値をもつような a の範囲は a < -2。
（a = -2 では f''(0) = 0 で判定できないので，(イ) の増減を使う。） -/
theorem part2 (a : ℝ) : IsLocalMax (f a) 0 ↔ a ∈ Iio (-2) := by
  rw [mem_Iio]
  constructor
  · intro h
    rcases lt_trichotomy a (-2) with ha | rfl | ha
    · exact ha
    · exact absurd h (not_isLocalMax_neg_two 0)
    · exact absurd h (not_isLocalMax_zero ha)
  · intro ha
    refine isLocalMax_of_deriv_deriv_neg ?_ (deriv_f_zero a)
      (differentiable_f a).continuous.continuousAt
    rw [deriv_deriv_f_zero]
    linarith

end Alt.SecondDerivative

namespace Alt.Factorization

/-- f(x) - f(0) = x²(x² + (4a/3)x + a + 2)。 -/
theorem f_sub_f_zero (a x : ℝ) : f a x - f a 0 = x ^ 2 * (x ^ 2 + 4 * a / 3 * x + a + 2) := by
  simp only [f]
  ring

/-- a < -2 のとき，x = 0 の近くで x² + (4a/3)x + a + 2 < 0。 -/
theorem eventually_neg {a : ℝ} (ha : a < -2) :
    ∀ᶠ x in 𝓝 0, x ^ 2 + 4 * a / 3 * x + a + 2 < 0 := by
  have hc : Continuous fun x : ℝ ↦ x ^ 2 + 4 * a / 3 * x + a + 2 := by fun_prop
  exact (hc.tendsto 0).eventually_lt_const (by norm_num; linarith)

/-- a ≥ -2 のとき，x = 0 の左側の近くで x² + (4a/3)x + a + 2 > 0。 -/
theorem eventually_pos_left {a : ℝ} (ha : -2 ≤ a) :
    ∀ᶠ x in 𝓝[<] 0, 0 < x ^ 2 + 4 * a / 3 * x + a + 2 := by
  rcases ha.lt_or_eq with ha | rfl
  · have hc : Continuous fun x : ℝ ↦ x ^ 2 + 4 * a / 3 * x + a + 2 := by fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually_const_lt (by norm_num; linarith))
  · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
    nlinarith

/-- a < -2 のとき，x = 0 の近くで f(x) - f(0) ≤ 0 なので，f は x = 0 で極大。 -/
theorem isLocalMax_zero {a : ℝ} (ha : a < -2) : IsLocalMax (f a) 0 := by
  filter_upwards [eventually_neg ha] with x hx
  have := f_sub_f_zero a x
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hx.le]

/-- a ≥ -2 のとき，x = 0 の左側の近くで f(x) - f(0) > 0 なので，f は x = 0 で極大値をとらない。 -/
theorem not_isLocalMax_zero {a : ℝ} (ha : -2 ≤ a) : ¬IsLocalMax (f a) 0 := by
  intro hmax
  obtain ⟨x, hx, hpos, hxneg⟩ := ((hmax.filter_mono nhdsWithin_le_nhds).and
    ((eventually_pos_left ha).and self_mem_nhdsWithin)).exists
  have hxneg : x < 0 := hxneg
  have := f_sub_f_zero a x
  nlinarith [mul_pos (mul_pos_of_neg_of_neg hxneg hxneg) hpos]

/-- (2) 別解（f(x) - f(0) の因数分解）：f(x) が x = 0 で極大値をもつような a の範囲は a < -2。 -/
theorem part2 (a : ℝ) : IsLocalMax (f a) 0 ↔ a ∈ Iio (-2) := by
  rw [mem_Iio]
  exact ⟨fun h ↦ lt_of_not_ge fun ha ↦ not_isLocalMax_zero ha h, isLocalMax_zero⟩

end Alt.Factorization

end NyushiMath.Tohoku.Y2025.Science.Problem03
