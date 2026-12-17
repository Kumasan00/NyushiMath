module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第7問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem07/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem07

open Filter Topology Real

/-- 関数 f(x) = (16 - x²)/√(x⁴ - 2x² + 16)（根号の中は (x² - 1)² + 15 > 0）。 -/
noncomputable def f (x : ℝ) : ℝ := (16 - x ^ 2) / √(x ^ 4 - 2 * x ^ 2 + 16)

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 曲線 y = f(x) の x = a における接線：点 (a, f(a)) を通り，傾きが微分係数 f'(a) の直線。 -/
noncomputable def tangent (a : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f a * (X.1 - a) + f a}

/-- 根号の中は正：x⁴ - 2x² + 16 = (x² - 1)² + 15 > 0。 -/
theorem radicand_pos (x : ℝ) : 0 < x ^ 4 - 2 * x ^ 2 + 16 := by
  nlinarith [sq_nonneg (x ^ 2 - 1)]

/-- 根号の中 x⁴ - 2x² + 16 の導関数は 4x³ - 4x。 -/
theorem hasDerivAt_radicand (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 4 - 2 * y ^ 2 + 16) (4 * x ^ 3 - 4 * x) x := by
  have := ((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 2 x).const_mul 2)).add_const 16
  convert this using 1
  push_cast
  ring

/-- 商の微分により f'(x) = -30x³/(x⁴ - 2x² + 16)^(3/2)。 -/
theorem hasDerivAt_f (x : ℝ) :
    HasDerivAt f (-30 * x ^ 3 / ((x ^ 4 - 2 * x ^ 2 + 16) * √(x ^ 4 - 2 * x ^ 2 + 16))) x := by
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  have hss := Real.sq_sqrt hD.le
  have h1 : HasDerivAt (fun y : ℝ ↦ 16 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 16
  have h : HasDerivAt f _ x := h1.div ((hasDerivAt_radicand x).sqrt hD.ne') hs.ne'
  refine h.congr_deriv ?_
  generalize √(x ^ 4 - 2 * x ^ 2 + 16) = s at hs hss ⊢
  rw [← hss]
  field_simp
  linear_combination (-4 * x) * hss

/-- f' の式：f'(x) = -30x³/(x⁴ - 2x² + 16)^(3/2)。 -/
theorem deriv_f : deriv f = fun x : ℝ ↦
    -30 * x ^ 3 / ((x ^ 4 - 2 * x ^ 2 + 16) * √(x ^ 4 - 2 * x ^ 2 + 16)) :=
  funext fun x ↦ (hasDerivAt_f x).deriv

/-- f' を微分して f''(x) = 90x²(x⁴ - 16)/(x⁴ - 2x² + 16)^(5/2)。 -/
theorem hasDerivAt_deriv_f (x : ℝ) :
    HasDerivAt (deriv f) (90 * x ^ 2 * (x ^ 4 - 16) /
      ((x ^ 4 - 2 * x ^ 2 + 16) ^ 2 * √(x ^ 4 - 2 * x ^ 2 + 16))) x := by
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  have hss := Real.sq_sqrt hD.le
  have h1 : HasDerivAt (fun y : ℝ ↦ -30 * y ^ 3) (-30 * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (-30)
  have h2 := (hasDerivAt_radicand x).mul ((hasDerivAt_radicand x).sqrt hD.ne')
  rw [deriv_f]
  have h : HasDerivAt (fun y : ℝ ↦
      -30 * y ^ 3 / ((y ^ 4 - 2 * y ^ 2 + 16) * √(y ^ 4 - 2 * y ^ 2 + 16))) _ x :=
    h1.div h2 (mul_pos hD hs).ne'
  refine h.congr_deriv ?_
  generalize √(x ^ 4 - 2 * x ^ 2 + 16) = s at hs hss ⊢
  rw [← hss]
  field_simp
  linear_combination (-180 * x ^ 2) * hss

/-- f'' の式：f''(x) = 90x²(x⁴ - 16)/(x⁴ - 2x² + 16)^(5/2)。 -/
theorem deriv2_f (x : ℝ) : deriv^[2] f x = 90 * x ^ 2 * (x ^ 4 - 16) /
    ((x ^ 4 - 2 * x ^ 2 + 16) ^ 2 * √(x ^ 4 - 2 * x ^ 2 + 16)) := by
  rw [Function.iterate_succ_apply, Function.iterate_one]
  exact (hasDerivAt_deriv_f x).deriv

/-- f はすべての実数で微分可能（`deriv f` は f' そのもの）。 -/
theorem differentiable_f : Differentiable ℝ f :=
  fun x ↦ (hasDerivAt_f x).differentiableAt

/-- f' もすべての実数で微分可能（`deriv^[2] f` は f'' そのもの）。 -/
theorem differentiable_deriv_f : Differentiable ℝ (deriv f) :=
  fun x ↦ (hasDerivAt_deriv_f x).differentiableAt

/-- (1) f'(x) = 0 を満たす実数 x は x = 0 のみ。 -/
theorem part1 : {x | deriv f x = 0} = {0} := by
  ext x
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, deriv_f]
  rw [div_eq_zero_iff, or_iff_left (mul_pos hD hs).ne']
  constructor
  · intro h
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith)
  · rintro rfl
    ring

/-- (2) f''(x) = 0 を満たす実数 x は x = 0, ±2。 -/
theorem part2 : {x | deriv^[2] f x = 0} = {-2, 0, 2} := by
  ext x
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, deriv2_f]
  rw [div_eq_zero_iff, or_iff_left (mul_pos (pow_pos hD 2) hs).ne']
  have : 90 * x ^ 2 * (x ^ 4 - 16) = 90 * x ^ 2 * ((x + 2) * (x - 2) * (x ^ 2 + 4)) := by ring
  rw [this]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        ((mul_eq_zero.1 h).resolve_left (by norm_num))))
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inr (by linarith))
      · nlinarith [sq_nonneg x]
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- f は偶関数：f(-x) = f(x)（y 軸対称）。 -/
theorem f_neg (x : ℝ) : f (-x) = f x := by
  simp only [f, even_two.neg_pow, (show Even 4 by decide).neg_pow]

/-- f' の符号：x < 0 で f'(x) > 0。 -/
theorem deriv_f_pos {x : ℝ} (hx : x < 0) : 0 < deriv f x := by
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  rw [deriv_f]
  exact div_pos (by nlinarith [pow_pos (neg_pos.2 hx) 3]) (mul_pos hD hs)

/-- f' の符号：x > 0 で f'(x) < 0。 -/
theorem deriv_f_neg {x : ℝ} (hx : 0 < x) : deriv f x < 0 := by
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  rw [deriv_f]
  exact div_neg_of_neg_of_pos (by nlinarith [pow_pos hx 3]) (mul_pos hD hs)

/-- f は x ≤ 0 で増加。 -/
theorem strictMonoOn_f : StrictMonoOn f (Set.Iic 0) :=
  strictMonoOn_of_deriv_pos (convex_Iic 0) differentiable_f.continuous.continuousOn
    fun x hx ↦ deriv_f_pos (by rwa [interior_Iic] at hx)

/-- f は x ≥ 0 で減少。 -/
theorem strictAntiOn_f : StrictAntiOn f (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) differentiable_f.continuous.continuousOn
    fun x hx ↦ deriv_f_neg (by rwa [interior_Ici] at hx)

/-- f(0) = 16/√16 = 4。 -/
theorem f_zero : f 0 = 4 := by
  have : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [f, this]

/-- 増減より，f(x) ≤ f(0) = 4。 -/
theorem f_le_four (x : ℝ) : f x ≤ 4 := by
  rw [← f_zero]
  rcases le_total x 0 with hx | hx
  · exact strictMonoOn_f.monotoneOn hx (le_refl (0 : ℝ)) hx
  · exact strictAntiOn_f.antitoneOn (le_refl (0 : ℝ)) hx hx

/-- f(x) = 0 となるのは 16 - x² = 0，すなわち x = ±4 のとき。 -/
theorem f_eq_zero_iff (x : ℝ) : f x = 0 ↔ x = -4 ∨ x = 4 := by
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 (radicand_pos x)
  rw [f, div_eq_zero_iff, or_iff_left hs.ne']
  constructor
  · intro h
    have : (x + 4) * (x - 4) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- f'' の符号：|x| > 2 で f''(x) > 0。 -/
theorem deriv2_f_pos {x : ℝ} (hx : 4 < x ^ 2) : 0 < deriv^[2] f x := by
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  rw [deriv2_f]
  exact div_pos (by nlinarith) (mul_pos (pow_pos hD 2) hs)

/-- f'' の符号：0 < |x| < 2 で f''(x) < 0。 -/
theorem deriv2_f_neg {x : ℝ} (hx₀ : x ≠ 0) (hx : x ^ 2 < 4) : deriv^[2] f x < 0 := by
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  have hx2 : 0 < x ^ 2 := by positivity
  have h4 : x ^ 4 < 16 := by nlinarith
  rw [deriv2_f]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    (mul_pos (pow_pos hD 2) hs)

/-- x < -2 で下に凸。 -/
theorem strictConvexOn_Iio : StrictConvexOn ℝ (Set.Iio (-2)) f :=
  strictConvexOn_of_deriv2_pos' (convex_Iio _) differentiable_f.continuous.continuousOn
    fun x (hx : x < -2) ↦ deriv2_f_pos (by nlinarith)

/-- x > 2 で下に凸。 -/
theorem strictConvexOn_Ioi : StrictConvexOn ℝ (Set.Ioi 2) f :=
  strictConvexOn_of_deriv2_pos' (convex_Ioi _) differentiable_f.continuous.continuousOn
    fun x (hx : 2 < x) ↦ deriv2_f_pos (by nlinarith)

/-- f' は -2 ≤ x ≤ 0 と 0 ≤ x ≤ 2 で減少するので，-2 ≤ x ≤ 2 で減少する。 -/
theorem strictAntiOn_deriv_f : StrictAntiOn (deriv f) (Set.Icc (-2) 2) := by
  have hc := differentiable_deriv_f.continuous.continuousOn (s := Set.Icc (-2 : ℝ) 0)
  have hc' := differentiable_deriv_f.continuous.continuousOn (s := Set.Icc (0 : ℝ) 2)
  have h₁ : StrictAntiOn (deriv f) (Set.Icc (-2) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc fun x hx ↦ by
      rw [interior_Icc] at hx
      exact deriv2_f_neg hx.2.ne (by nlinarith [hx.1, hx.2])
  have h₂ : StrictAntiOn (deriv f) (Set.Icc 0 2) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc' fun x hx ↦ by
      rw [interior_Icc] at hx
      exact deriv2_f_neg hx.1.ne' (by nlinarith [hx.1, hx.2])
  have := h₁.union h₂ (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  rwa [Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

/-- |x| < 2 で上に凸。 -/
theorem strictConcaveOn_Ioo : StrictConcaveOn ℝ (Set.Ioo (-2) 2) f :=
  StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo _ _)
    differentiable_f.continuous.continuousOn
    (strictAntiOn_deriv_f.mono (interior_subset.trans Set.Ioo_subset_Icc_self))

/-- 区間 p < x < q で下に凸かつ上に凸ということはない。 -/
theorem false_of_strictConvexOn_of_strictConcaveOn {g : ℝ → ℝ} {s t : Set ℝ} {p q : ℝ}
    (hpq : p < q) (h₁ : StrictConvexOn ℝ s g) (h₂ : StrictConcaveOn ℝ t g)
    (hs : Set.Ioo p q ⊆ s) (ht : Set.Ioo p q ⊆ t) : False := by
  have hx : p + (q - p) / 3 ∈ Set.Ioo p q := ⟨by linarith, by linarith⟩
  have hy : p + 2 * (q - p) / 3 ∈ Set.Ioo p q := ⟨by linarith, by linarith⟩
  have hxy : p + (q - p) / 3 ≠ p + 2 * (q - p) / 3 := by intro h; linarith
  have e₁ := h₁.2 (hs hx) (hs hy) hxy (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have e₂ := h₂.2 (ht hx) (ht hy) hxy (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  linarith

/-- √24 = 2√6。 -/
theorem sqrt_24 : √(24 : ℝ) = 2 * √6 := by
  rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- f(±2) = 12/√24 = √6。 -/
theorem f_two : f 2 = √6 ∧ f (-2) = √6 := by
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hpos : 0 < √(6 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have : f 2 = √6 := by
    norm_num [f, sqrt_24]
    field_simp
    linarith
  exact ⟨this, by rw [f_neg, this]⟩

/-- 変曲点は (±2, √6)：x = ±2 の左右で凹凸が入れ替わり，それ以外の点では入れ替わらない。 -/
theorem isInflectionPoint_iff (Q : ℝ × ℝ) :
    IsInflectionPoint f Q ↔ Q = (-2, √6) ∨ Q = (2, √6) := by
  constructor
  · rintro ⟨hQ, ε, hε, h⟩
    obtain ⟨a, b⟩ := Q
    simp only at hQ h
    subst hQ
    suffices ha : a = -2 ∨ a = 2 by
      rcases ha with rfl | rfl
      · exact Or.inl (by rw [f_two.2])
      · exact Or.inr (by rw [f_two.1])
    by_contra ha
    push Not at ha
    rcases lt_trichotomy a (-2) with h₁ | h₁ | h₁
    · rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact false_of_strictConvexOn_of_strictConcaveOn (p := a) (q := min (a + ε) (-2))
          (lt_min (by linarith) h₁) strictConvexOn_Iio h
          (fun x hx ↦ show x < -2 from hx.2.trans_le (min_le_right _ _))
          (fun x hx ↦ ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)
      · exact false_of_strictConvexOn_of_strictConcaveOn (p := a - ε) (q := a)
          (by linarith) strictConvexOn_Iio h
          (fun x hx ↦ show x < -2 from hx.2.trans h₁) le_rfl
    · exact ha.1 h₁
    rcases lt_trichotomy a 2 with h₂ | h₂ | h₂
    · rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact false_of_strictConvexOn_of_strictConcaveOn (p := max (a - ε) (-2)) (q := a)
          (max_lt (by linarith) h₁) h strictConcaveOn_Ioo
          (fun x hx ↦ ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩)
          (fun x hx ↦ ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans h₂⟩)
      · exact false_of_strictConvexOn_of_strictConcaveOn (p := a) (q := min (a + ε) 2)
          (lt_min (by linarith) h₂) h strictConcaveOn_Ioo
          (fun x hx ↦ ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩)
          (fun x hx ↦ ⟨h₁.trans hx.1, hx.2.trans_le (min_le_right _ _)⟩)
    · exact ha.2 h₂
    · rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact false_of_strictConvexOn_of_strictConcaveOn (p := a) (q := a + ε)
          (by linarith) strictConvexOn_Ioi h (fun x hx ↦ show 2 < x from h₂.trans hx.1) le_rfl
      · exact false_of_strictConvexOn_of_strictConcaveOn (p := max (a - ε) 2) (q := a)
          (max_lt (by linarith) h₂) strictConvexOn_Ioi h
          (fun x hx ↦ show 2 < x from (le_max_right _ _).trans_lt hx.1)
          (fun x hx ↦ ⟨(le_max_left _ _).trans_lt hx.1, hx.2⟩)
  · rintro (rfl | rfl)
    · refine ⟨f_two.2.symm, 2, by norm_num, Or.inl ⟨?_, ?_⟩⟩
      · exact strictConvexOn_Iio.subset (fun x hx ↦ show x < -2 by simpa using hx.2)
          (convex_Ioo _ _)
      · exact strictConcaveOn_Ioo.subset (fun x hx ↦ ⟨by simpa using hx.1, by
          have := hx.2; norm_num at this; linarith⟩) (convex_Ioo _ _)
    · refine ⟨f_two.1.symm, 2, by norm_num, Or.inr ⟨?_, ?_⟩⟩
      · exact strictConcaveOn_Ioo.subset (fun x hx ↦ ⟨by
          have := hx.1; norm_num at this; linarith, by simpa using hx.2⟩) (convex_Ioo _ _)
      · exact strictConvexOn_Ioi.subset (fun x hx ↦ show 2 < x by simpa using hx.1) (convex_Ioo _ _)

/-- x ≠ 0 のとき，分子・分母を x² で割ると f(x) = (16/x² - 1)/√(1 - 2/x² + 16/x⁴)。 -/
theorem f_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    f x = (16 * x⁻¹ ^ 2 - 1) / √(1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4) := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hE : 0 < 1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4 := by nlinarith [sq_nonneg (4 * x⁻¹ ^ 2 - 1)]
  have hD : x ^ 4 - 2 * x ^ 2 + 16 = (x ^ 2) ^ 2 * (1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4) := by
    field_simp
  have hs : √(x ^ 4 - 2 * x ^ 2 + 16) = x ^ 2 * √(1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4) := by
    rw [hD, Real.sqrt_mul (by positivity), Real.sqrt_sq hx2.le]
  have hsE : 0 < √(1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4) := Real.sqrt_pos.2 hE
  rw [f, hs]
  field_simp

/-- x → ∞ で f(x) → -1。 -/
theorem tendsto_f_atTop : Tendsto f atTop (𝓝 (-1)) := by
  have hc : ContinuousAt (fun u : ℝ ↦ (16 * u ^ 2 - 1) / √(1 - 2 * u ^ 2 + 16 * u ^ 4)) 0 :=
    ContinuousAt.div (by fun_prop : Continuous fun u : ℝ ↦ 16 * u ^ 2 - 1).continuousAt
      (by fun_prop : Continuous fun u : ℝ ↦ √(1 - 2 * u ^ 2 + 16 * u ^ 4)).continuousAt
      (by norm_num)
  have h := hc.tendsto.comp tendsto_inv_atTop_zero
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using (f_eq_of_ne_zero hx.ne').symm

/-- x → -∞ で f(x) → -1（f は偶関数）。 -/
theorem tendsto_f_atBot : Tendsto f atBot (𝓝 (-1)) := by
  have := tendsto_f_atTop.comp tendsto_neg_atBot_atTop
  refine this.congr fun x ↦ ?_
  simp [f_neg]

/-- グラフは y = -1 より上にある：f(x) > -1。 -/
theorem neg_one_lt_f (x : ℝ) : -1 < f x := by
  have hD := radicand_pos x
  have hs : 0 < √(x ^ 4 - 2 * x ^ 2 + 16) := Real.sqrt_pos.2 hD
  have hss := Real.sq_sqrt hD.le
  rw [f, lt_div_iff₀ hs]
  by_contra h
  push Not at h
  nlinarith

/-- (3) y = f(x) のグラフは y 軸対称で，x ≤ 0 で増加，x ≥ 0 で減少し，最高点は (0, 4)，
x 軸との交点は (±4, 0)。|x| < 2 で上に凸，x < -2，x > 2 で下に凸であり，変曲点は (±2, √6) の
2点。x → ±∞ で f(x) → -1（漸近線 y = -1）で，グラフは y = -1 より上にある。 -/
theorem part3 :
    (∀ x, f (-x) = f x) ∧
      StrictMonoOn f (Set.Iic 0) ∧ StrictAntiOn f (Set.Ici 0) ∧
      IsGreatest (Set.range f) 4 ∧ f 0 = 4 ∧ {x | f x = 0} = {-4, 4} ∧
      StrictConvexOn ℝ (Set.Iio (-2)) f ∧ StrictConcaveOn ℝ (Set.Ioo (-2) 2) f ∧
      StrictConvexOn ℝ (Set.Ioi 2) f ∧
      {Q | IsInflectionPoint f Q} = {(-2, √6), (2, √6)} ∧
      Tendsto f atTop (𝓝 (-1)) ∧ Tendsto f atBot (𝓝 (-1)) ∧ (∀ x, -1 < f x) := by
  refine ⟨f_neg, strictMonoOn_f, strictAntiOn_f, ⟨⟨0, f_zero⟩, ?_⟩, f_zero, ?_, strictConvexOn_Iio,
    strictConcaveOn_Ioo, strictConvexOn_Ioi, ?_, tendsto_f_atTop, tendsto_f_atBot, neg_one_lt_f⟩
  · rintro _ ⟨x, rfl⟩
    exact f_le_four x
  · ext x
    simp [f_eq_zero_iff]
  · ext Q
    simp [isInflectionPoint_iff]

/-- 証明用：曲線 y = f(x) の x = a における接線の y 切片 g(a) = f(a) - a f'(a)。 -/
noncomputable def g (a : ℝ) : ℝ := f a - a * deriv f a

/-- 点 (0, t) が x = a における接線上にある ⇔ t = f(a) - a f'(a) = g(a)。 -/
theorem mem_tangent_iff (a t : ℝ) : ((0 : ℝ), t) ∈ tangent a ↔ t = g a := by
  simp only [tangent, g, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- g'(x) = f'(x) - f'(x) - x f''(x) = -x f''(x)。 -/
theorem hasDerivAt_g (x : ℝ) : HasDerivAt g (-(x * deriv^[2] f x)) x := by
  have h := (hasDerivAt_f x).sub ((hasDerivAt_id x).mul (hasDerivAt_deriv_f x))
  refine h.congr_deriv ?_
  rw [deriv2_f, deriv_f]
  simp only [id]
  ring

/-- g は連続。 -/
theorem continuous_g : Continuous g :=
  differentiable_f.continuous.sub (continuous_id.mul differentiable_deriv_f.continuous)

/-- g は偶関数：g(-x) = g(x)。 -/
theorem g_neg (x : ℝ) : g (-x) = g x := by
  simp only [g, f_neg, deriv_f, even_two.neg_pow, (show Even 4 by decide).neg_pow,
    Odd.neg_pow (show Odd 3 by decide)]
  ring

/-- g は 0 ≤ x ≤ 2 で増加（0 < x < 2 で g'(x) = -x f''(x) > 0）。 -/
theorem strictMonoOn_g : StrictMonoOn g (Set.Icc 0 2) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 2) continuous_g.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [(hasDerivAt_g x).deriv]
    exact neg_pos.2 (mul_neg_of_pos_of_neg hx.1 (deriv2_f_neg hx.1.ne' (by nlinarith [hx.1, hx.2])))

/-- g は x ≥ 2 で減少（x > 2 で g'(x) = -x f''(x) < 0）。 -/
theorem strictAntiOn_g : StrictAntiOn g (Set.Ici 2) :=
  strictAntiOn_of_deriv_neg (convex_Ici 2) continuous_g.continuousOn fun x hx ↦ by
    rw [interior_Ici] at hx
    have hx : 2 < x := hx
    rw [(hasDerivAt_g x).deriv]
    exact neg_neg_of_pos (mul_pos (by linarith) (deriv2_f_pos (by nlinarith)))

/-- 極大値 g(2) = f(2) - 2f'(2) = √6 + 5√6/3 = 8√6/3。 -/
theorem g_two : g 2 = 8 * √6 / 3 := by
  have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hpos : 0 < √(6 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [g, f_two.1, deriv_f]
  norm_num [sqrt_24]
  field_simp
  linarith

/-- 極小値 g(0) = f(0) = 4。 -/
theorem g_zero : g 0 = 4 := by
  simp [g, f_zero]

/-- x ≠ 0 のとき，x f'(x) = -30x⁴/(x⁴ - 2x² + 16)^(3/2) = -30(1/x²)/(1 - 2/x² + 16/x⁴)^(3/2)。 -/
theorem mul_deriv_f_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    x * deriv f x = -30 * x⁻¹ ^ 2 / ((1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4) *
      √(1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4)) := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hE : 0 < 1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4 := by nlinarith [sq_nonneg (4 * x⁻¹ ^ 2 - 1)]
  have hD : x ^ 4 - 2 * x ^ 2 + 16 = (x ^ 2) ^ 2 * (1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4) := by
    field_simp
  have hs : √(x ^ 4 - 2 * x ^ 2 + 16) = x ^ 2 * √(1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4) := by
    rw [hD, Real.sqrt_mul (by positivity), Real.sqrt_sq hx2.le]
  have hsE : 0 < √(1 - 2 * x⁻¹ ^ 2 + 16 * x⁻¹ ^ 4) := Real.sqrt_pos.2 hE
  rw [deriv_f]
  dsimp only
  rw [hs, hD]
  field_simp

/-- x → ∞ で x f'(x) → 0。 -/
theorem tendsto_mul_deriv_f_atTop : Tendsto (fun x ↦ x * deriv f x) atTop (𝓝 0) := by
  have hE (u : ℝ) : 0 < 1 - 2 * u ^ 2 + 16 * u ^ 4 := by nlinarith [sq_nonneg (4 * u ^ 2 - 1)]
  have hc : Continuous fun u : ℝ ↦ -30 * u ^ 2 / ((1 - 2 * u ^ 2 + 16 * u ^ 4) *
      √(1 - 2 * u ^ 2 + 16 * u ^ 4)) :=
    Continuous.div (by fun_prop : Continuous fun u : ℝ ↦ -30 * u ^ 2)
      (by fun_prop : Continuous fun u : ℝ ↦ (1 - 2 * u ^ 2 + 16 * u ^ 4) *
        √(1 - 2 * u ^ 2 + 16 * u ^ 4))
      fun u ↦ (mul_pos (hE u) (Real.sqrt_pos.2 (hE u))).ne'
  have h := (hc.tendsto 0).comp tendsto_inv_atTop_zero
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [mul_deriv_f_eq_of_ne_zero hx.ne', Function.comp_apply]
  ring

/-- x → ∞ で g(x) = f(x) - x f'(x) → -1 - 0 = -1。 -/
theorem tendsto_g_atTop : Tendsto g atTop (𝓝 (-1)) := by
  have := tendsto_f_atTop.sub tendsto_mul_deriv_f_atTop
  rw [sub_zero] at this
  exact this

/-- x ≥ 0 で g(x) ≤ g(2) = 8√6/3。 -/
theorem g_le {x : ℝ} (hx : 0 ≤ x) : g x ≤ 8 * √6 / 3 := by
  rw [← g_two]
  rcases le_total x 2 with h | h
  · exact strictMonoOn_g.monotoneOn ⟨hx, h⟩ ⟨by norm_num, le_rfl⟩ h
  · exact strictAntiOn_g.antitoneOn (le_refl (2 : ℝ)) h h

/-- x ≥ 0 で g(x) > -1：0 ≤ x ≤ 2 では g(x) ≥ g(0) = 4，x ≥ 2 では g は減少して -1 に近づく。 -/
theorem neg_one_lt_g {x : ℝ} (hx : 0 ≤ x) : -1 < g x := by
  rcases le_total x 2 with h | h
  · have := strictMonoOn_g.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hx, h⟩ hx
    rw [g_zero] at this
    linarith
  · have h₁ : g (x + 1) < g x :=
      strictAntiOn_g (show 2 ≤ x from h) (show 2 ≤ x + 1 by linarith) (lt_add_one x)
    have h₂ : -1 ≤ g (x + 1) := by
      refine le_of_tendsto tendsto_g_atTop ?_
      filter_upwards [eventually_ge_atTop (x + 1)] with y hy
      exact strictAntiOn_g.antitoneOn (show 2 ≤ x + 1 by linarith)
        (show 2 ≤ y by linarith) hy
    linarith

/-- (4) 点 (0, t) から曲線 y = f(x) に接線が引けるような t の範囲は -1 < t ≤ 8√6/3。 -/
theorem part4 (t : ℝ) :
    (∃ a, ((0 : ℝ), t) ∈ tangent a) ↔ t ∈ Set.Ioc (-1) (8 * √6 / 3) := by
  simp only [mem_tangent_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have ha : g a = g |a| := by
      rcases abs_choice a with h | h <;> rw [h]
      rw [g_neg]
    rw [ha]
    exact ⟨neg_one_lt_g (abs_nonneg a), g_le (abs_nonneg a)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨N, hN, hgN⟩ : ∃ N, 2 ≤ N ∧ g N < t :=
      ((eventually_ge_atTop 2).and (tendsto_g_atTop.eventually (gt_mem_nhds h₁))).exists
    obtain ⟨a, -, ha⟩ := intermediate_value_Icc' hN continuous_g.continuousOn
      ⟨hgN.le, g_two ▸ h₂⟩
    exact ⟨a, ha.symm⟩

end NyushiMath.Chiba.Y2025.General.Problem07
