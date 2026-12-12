module

public import Mathlib

/-!
# 東北大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Humanities.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = x⁴ - x²。 -/
def f (x : ℝ) : ℝ := x ^ 4 - x ^ 2

/-- 曲線 y = f(x)。 -/
def curve : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 L は x 軸と平行：L は y = c の形の直線。 -/
def IsHorizontal (L : Set (ℝ × ℝ)) : Prop := ∃ c, L = {X | X.2 = c}

/-- ℓ の条件：x 軸と平行な直線 ℓ は曲線 y = f(x) 上の相異なる2点における接線である。 -/
def IsDoubleTangent (ℓ : Set (ℝ × ℝ)) : Prop :=
  IsHorizontal ℓ ∧ ∃ s t, s ≠ t ∧ tangent s = ℓ ∧ tangent t = ℓ

/-- m の条件：直線 m は ℓ と異なり，曲線 y = f(x) とちょうど2つの共有点をもち，x 軸と平行。 -/
def IsSecant (ℓ m : Set (ℝ × ℝ)) : Prop :=
  m ≠ ℓ ∧ (m ∩ curve).encard = 2 ∧ IsHorizontal m

/-- 直線 L と曲線 y = f(x) で囲まれる部分：曲線上にも L 上にもない点のうち，曲線と L を
横切らずに行ける範囲（曲線と L の和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（面積は変わらない）。 -/
def enclosed (L : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p ∉ curve ∪ L ∧ Bornology.IsBounded (connectedComponentIn (curve ∪ L)ᶜ p)}

/-- 直線 L と曲線 y = f(x) で囲まれる部分の面積。 -/
noncomputable def area (L : Set (ℝ × ℝ)) : ℝ := (volume (enclosed L)).toReal

/-- f(x) = x⁴ - x² の導関数は f'(x) = 4x³ - 2x。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (4 * x ^ 3 - 2 * x) x := by
  have h := (hasDerivAt_pow 4 x).sub (hasDerivAt_pow 2 x)
  norm_num at h
  exact h

/-- f'(x) = 4x³ - 2x。 -/
theorem deriv_f : deriv f = fun x ↦ 4 * x ^ 3 - 2 * x :=
  funext fun x ↦ (hasDerivAt_f x).deriv

/-- f は連続。 -/
theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- f(-x) = f(x)（f は偶関数）。 -/
theorem f_neg (x : ℝ) : f (-x) = f x := by
  unfold f
  ring

/-- (√2/2)² = 1/2。 -/
theorem sq_sqrt_two_div_two : (√2 / 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- √2/2 > 0。 -/
theorem sqrt_two_div_two_pos : 0 < √2 / 2 := by positivity

/-- √2/2 < 1。 -/
theorem sqrt_two_div_two_lt_one : √2 / 2 < 1 := by
  nlinarith [sq_sqrt_two_div_two, sqrt_two_div_two_pos]

/-- f'(x) = 2x(2x² - 1)。 -/
theorem deriv_f_eq (x : ℝ) : deriv f x = 2 * x * (2 * x ^ 2 - 1) := by
  rw [deriv_f]
  ring

/-- f(x) + 1/4 = (x² - 1/2)²。 -/
theorem f_add_quarter (x : ℝ) : f x + 1 / 4 = (x ^ 2 - 1 / 2) ^ 2 := by
  unfold f
  ring

/-- f(x) ≥ -1/4。 -/
theorem neg_quarter_le_f (x : ℝ) : -1 / 4 ≤ f x := by
  nlinarith [f_add_quarter x, sq_nonneg (x ^ 2 - 1 / 2)]

/-- f(√2/2) = -1/4。 -/
theorem f_sqrt_two_div_two : f (√2 / 2) = -1 / 4 := by
  have h := f_add_quarter (√2 / 2)
  rw [sq_sqrt_two_div_two] at h
  linarith

/-- f(-√2/2) = -1/4。 -/
theorem f_neg_sqrt_two_div_two : f (-(√2 / 2)) = -1 / 4 := by
  rw [f_neg, f_sqrt_two_div_two]

/-- x < -√2/2 で f'(x) < 0 だから，f は x ≤ -√2/2 で減少する。 -/
theorem strictAntiOn_Iic : StrictAntiOn f (Set.Iic (-(√2 / 2))) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _) continuous_f.continuousOn
  intro x hx
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [deriv_f_eq]
  have h := sqrt_two_div_two_pos
  have : 1 / 2 < x ^ 2 := by nlinarith [sq_sqrt_two_div_two]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- -√2/2 < x < 0 で f'(x) > 0 だから，f は -√2/2 ≤ x ≤ 0 で増加する。 -/
theorem strictMonoOn_Icc_neg : StrictMonoOn f (Set.Icc (-(√2 / 2)) 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_f.continuousOn
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f_eq]
  have : x ^ 2 < 1 / 2 := by nlinarith [sq_sqrt_two_div_two]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- 0 < x < √2/2 で f'(x) < 0 だから，f は 0 ≤ x ≤ √2/2 で減少する。 -/
theorem strictAntiOn_Icc : StrictAntiOn f (Set.Icc 0 (√2 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_f.continuousOn
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f_eq]
  have : x ^ 2 < 1 / 2 := by nlinarith [sq_sqrt_two_div_two]
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- x > √2/2 で f'(x) > 0 だから，f は x ≥ √2/2 で増加する。 -/
theorem strictMonoOn_Ici : StrictMonoOn f (Set.Ici (√2 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) continuous_f.continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_f_eq]
  have h := sqrt_two_div_two_pos
  have : 1 / 2 < x ^ 2 := by nlinarith [sq_sqrt_two_div_two]
  exact mul_pos (by linarith) (by linarith)

/-- -1 < x < 1 で f(x) = x²(x² - 1) ≤ 0 = f(0) だから，f は x = 0 で極大。 -/
theorem isLocalMax_zero : IsLocalMax f 0 := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with x hx
  have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  unfold f
  nlinarith [sq_nonneg x]

/-- f(x) ≥ -1/4 = f(a) ならば f は x = a で極小。 -/
theorem isLocalMin_of_eq {a : ℝ} (ha : f a = -1 / 4) : IsLocalMin f a :=
  Filter.Eventually.of_forall fun x ↦ ha ▸ neg_quarter_le_f x

/-- f(x) = x²(x - 1)(x + 1) = 0 となるのは x = -1, 0, 1。 -/
theorem zeros_eq : {x | f x = 0} = {-1, 0, 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' : x ^ 2 * (x - 1) * (x + 1) = 0 := by unfold f at h; linear_combination h
    rcases mul_eq_zero.1 h' with h' | h'
    · rcases mul_eq_zero.1 h' with h' | h'
      · exact Or.inr (Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h'))
      · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl | rfl) <;> norm_num [f]

/-- f(x) ≥ x - 2（f(x) - x + 2 = (x² - 1)² + (x - 1/2)² + 3/4）より，x → ∞ で f(x) → ∞。 -/
theorem tendsto_f_atTop : Tendsto f atTop atTop := by
  refine tendsto_atTop_mono (fun x ↦ ?_) (tendsto_atTop_add_const_right atTop (-2) tendsto_id)
  rw [id, f]
  nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x - 1 / 2)]

/-- f(x) ≥ -x - 2 より，x → -∞ で f(x) → ∞。 -/
theorem tendsto_f_atBot : Tendsto f atBot atTop := by
  refine tendsto_atTop_mono (fun x ↦ ?_)
    (tendsto_atTop_add_const_right atBot (-2) tendsto_neg_atBot_atTop)
  unfold f
  nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x + 1 / 2)]

/-- (1) f は x = 0 で極大値 0，x = ±√2/2 で極小値 -1/4 をとる。グラフは y 軸に関して対称で，
f は x ≤ -√2/2 で減少，-√2/2 ≤ x ≤ 0 で増加，0 ≤ x ≤ √2/2 で減少，x ≥ √2/2 で増加する。
f(x) = 0 となるのは x = -1, 0, 1 で，x = 0 では f'(0) = 0（x 軸に接する）。
x → ±∞ で f(x) → ∞。 -/
theorem part1 :
    IsLocalMax f 0 ∧ f 0 = 0 ∧
      IsLocalMin f (-(√2 / 2)) ∧ f (-(√2 / 2)) = -1 / 4 ∧
      IsLocalMin f (√2 / 2) ∧ f (√2 / 2) = -1 / 4 ∧
      (∀ x, f (-x) = f x) ∧
      StrictAntiOn f (Set.Iic (-(√2 / 2))) ∧ StrictMonoOn f (Set.Icc (-(√2 / 2)) 0) ∧
      StrictAntiOn f (Set.Icc 0 (√2 / 2)) ∧ StrictMonoOn f (Set.Ici (√2 / 2)) ∧
      {x | f x = 0} = {-1, 0, 1} ∧ deriv f 0 = 0 ∧
      Tendsto f atTop atTop ∧ Tendsto f atBot atTop := by
  exact ⟨isLocalMax_zero, by norm_num [f], isLocalMin_of_eq f_neg_sqrt_two_div_two,
    f_neg_sqrt_two_div_two, isLocalMin_of_eq f_sqrt_two_div_two, f_sqrt_two_div_two, f_neg,
    strictAntiOn_Iic, strictMonoOn_Icc_neg, strictAntiOn_Icc, strictMonoOn_Ici, zeros_eq,
    by rw [deriv_f_eq]; ring, tendsto_f_atTop, tendsto_f_atBot⟩

/-- x = t における接線が直線 y = c に一致するのは，傾き f'(t) が 0 で f(t) = c のとき。 -/
theorem tangent_eq_iff (t c : ℝ) : tangent t = {X | X.2 = c} ↔ deriv f t = 0 ∧ f t = c := by
  constructor
  · intro h
    have h₁ : (t, c) ∈ tangent t := by rw [h]; rfl
    have h₂ : (t + 1, c) ∈ tangent t := by rw [h]; rfl
    simp only [tangent, Set.mem_ofPred_eq, sub_self, mul_zero, zero_add, add_sub_cancel_left,
      mul_one] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hd, hf⟩
    ext X
    simp only [tangent, Set.mem_ofPred_eq, hd, zero_mul, zero_add, hf]

/-- f'(t) = 4t(t - √2/2)(t + √2/2) = 0 となるのは t = 0, ±√2/2。 -/
theorem deriv_eq_zero_iff (t : ℝ) :
    deriv f t = 0 ↔ t = 0 ∨ t = √2 / 2 ∨ t = -(√2 / 2) := by
  have e : deriv f t = 4 * t * (t - √2 / 2) * (t + √2 / 2) := by
    rw [deriv_f]
    linear_combination 4 * t * sq_sqrt_two_div_two
  rw [e]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> ring

/-- 接線の傾きが 0 となる点は，x = 0（f = 0）か x = ±√2/2（f = -1/4）。 -/
theorem eq_zero_or_f_eq_of_deriv {t : ℝ} (h : deriv f t = 0) : t = 0 ∨ f t = -1 / 4 := by
  rcases (deriv_eq_zero_iff t).1 h with h | h | h
  · exact Or.inl h
  · exact Or.inr (h ▸ f_sqrt_two_div_two)
  · exact Or.inr (h ▸ f_neg_sqrt_two_div_two)

/-- (2) 直線 ℓ の方程式は y = -1/4。 -/
theorem part2 (ℓ : Set (ℝ × ℝ)) : IsDoubleTangent ℓ ↔ ℓ = {X | X.2 = -1 / 4} := by
  constructor
  · rintro ⟨⟨c, rfl⟩, s, t, hst, hs, ht⟩
    obtain ⟨hds, hfs⟩ := (tangent_eq_iff s c).1 hs
    obtain ⟨hdt, hft⟩ := (tangent_eq_iff t c).1 ht
    -- 接点は x = 0, ±√2/2 のいずれかで，相異なる2点で接するのは y = -1/4 のとき
    have hc : c = -1 / 4 := by
      rcases eq_zero_or_f_eq_of_deriv hds with rfl | h₁
      · rcases eq_zero_or_f_eq_of_deriv hdt with rfl | h₂
        · exact absurd rfl hst
        · linarith
      · linarith
    rw [hc]
  · rintro rfl
    refine ⟨⟨_, rfl⟩, -(√2 / 2), √2 / 2, by linarith [sqrt_two_div_two_pos], ?_, ?_⟩
    · exact (tangent_eq_iff _ _).2
        ⟨(deriv_eq_zero_iff _).2 (Or.inr (Or.inr rfl)), f_neg_sqrt_two_div_two⟩
    · exact (tangent_eq_iff _ _).2
        ⟨(deriv_eq_zero_iff _).2 (Or.inr (Or.inl rfl)), f_sqrt_two_div_two⟩

/-- 直線 y = c（c ≠ -1/4）が曲線とちょうど2つの共有点をもつならば c > 0。c < -1/4 では
f(x) ≥ -1/4 より共有点はなく，-1/4 < c ≤ 0 では x < -√2/2，-√2/2 < x ≤ 0，x ≥ √2/2 の範囲に
1つずつ，少なくとも3つの共有点がある。 -/
theorem pos_of_encard_eq_two {c : ℝ} (hc : c ≠ -1 / 4)
    (h : ({X : ℝ × ℝ | X.2 = c} ∩ curve).encard = 2) : 0 < c := by
  by_contra hc0
  push Not at hc0
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · -- c < -1/4：共有点はない
    have : {X : ℝ × ℝ | X.2 = c} ∩ curve = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, curve, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl hy
      linarith [neg_quarter_le_f x]
    rw [this, Set.encard_empty] at h
    exact absurd h (by norm_num)
  · -- -1/4 < c ≤ 0：中間値の定理で3つの共有点をとる
    have hr := sqrt_two_div_two_pos
    have hr1 := sqrt_two_div_two_lt_one
    have hf0 : f 0 = 0 := by norm_num [f]
    have hf1 : f 1 = 0 := by norm_num [f]
    have hfm1 : f (-1) = 0 := by norm_num [f]
    obtain ⟨x₁, hx₁, hfx₁⟩ := intermediate_value_Icc' (by linarith : (-1 : ℝ) ≤ -(√2 / 2))
      continuous_f.continuousOn (show c ∈ Set.Icc (f (-(√2 / 2))) (f (-1)) by
        rw [f_neg_sqrt_two_div_two, hfm1]; exact ⟨hgt.le, hc0⟩)
    obtain ⟨x₂, hx₂, hfx₂⟩ := intermediate_value_Icc (by linarith : -(√2 / 2) ≤ (0 : ℝ))
      continuous_f.continuousOn (show c ∈ Set.Icc (f (-(√2 / 2))) (f 0) by
        rw [f_neg_sqrt_two_div_two, hf0]; exact ⟨hgt.le, hc0⟩)
    obtain ⟨x₃, hx₃, hfx₃⟩ := intermediate_value_Icc hr1.le
      continuous_f.continuousOn (show c ∈ Set.Icc (f (√2 / 2)) (f 1) by
        rw [f_sqrt_two_div_two, hf1]; exact ⟨hgt.le, hc0⟩)
    have hx₁' : x₁ ≠ -(√2 / 2) := by
      rintro rfl
      rw [f_neg_sqrt_two_div_two] at hfx₁
      linarith
    have hlt₁ : x₁ < x₂ := lt_of_lt_of_le (lt_of_le_of_ne hx₁.2 hx₁') hx₂.1
    have hlt₂ : x₂ < x₃ := by linarith [hx₂.2, hx₃.1]
    have hsub : {(x₁, c), (x₂, c), (x₃, c)} ⊆ {X : ℝ × ℝ | X.2 = c} ∩ curve := by
      rintro _ (rfl | rfl | rfl)
      · exact ⟨rfl, hfx₁.symm⟩
      · exact ⟨rfl, hfx₂.symm⟩
      · exact ⟨rfl, hfx₃.symm⟩
    have h3 : ({(x₁, c), (x₂, c), (x₃, c)} : Set (ℝ × ℝ)).encard = 3 :=
      Set.encard_eq_three.2 ⟨_, _, _, by simp [hlt₁.ne], by simp [(hlt₁.trans hlt₂).ne],
        by simp [hlt₂.ne], rfl⟩
    have := Set.encard_le_encard hsub
    rw [h3, h] at this
    exact absurd this (by norm_num)

/-- c > 0 のとき，直線 y = c と曲線の x > 0 の側の共有点の x 座標 α は α > 1 を満たす
（f(1) = 0 < c ≤ f(1 + c) と中間値の定理）。 -/
theorem exists_gt_one_f_eq {c : ℝ} (hc : 0 < c) : ∃ α, 1 < α ∧ f α = c := by
  have hf1 : f 1 = 0 := by norm_num [f]
  obtain ⟨α, hα, hfα⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 1 + c)
    continuous_f.continuousOn (show c ∈ Set.Icc (f 1) (f (1 + c)) by
      refine ⟨by rw [hf1]; exact hc.le, ?_⟩
      unfold f
      nlinarith [pow_pos hc 2, pow_pos hc 3, pow_pos hc 4])
  refine ⟨α, lt_of_le_of_ne hα.1 ?_, hfα⟩
  rintro rfl
  rw [hf1] at hfα
  exact hc.ne hfα

/-- f(x) - f(α) = (x² - α²)(x² + α² - 1)。 -/
theorem f_sub_f (x α : ℝ) : f x - f α = (x ^ 2 - α ^ 2) * (x ^ 2 + α ^ 2 - 1) := by
  unfold f
  ring

/-- α > 1 のとき，f(x) < f(α) となるのは -α < x < α のとき。 -/
theorem f_lt_f_iff {α : ℝ} (hα : 1 < α) (x : ℝ) : f x < f α ↔ x ∈ Set.Ioo (-α) α := by
  have e := f_sub_f x α
  have hpos : 0 < x ^ 2 + α ^ 2 - 1 := by nlinarith [sq_nonneg x]
  constructor
  · intro h
    have : x ^ 2 < α ^ 2 := by
      by_contra h'
      push Not at h'
      nlinarith
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    have : x ^ 2 < α ^ 2 := by nlinarith
    nlinarith

/-- 連続な2曲線 y = u(x)，y = v(x)（a < x < b で u < v）で挟まれた a < x < b の部分は連結。 -/
theorem isPreconnected_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x) :
    IsPreconnected (regionBetween u v (Set.Ioo a b)) := by
  have : regionBetween u v (Set.Ioo a b) =
      (fun q : ℝ × ℝ ↦ (q.1, u q.1 + q.2 * (v q.1 - u q.1))) '' (Set.Ioo a b ×ˢ Set.Ioo 0 1) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, h₁, h₂⟩
      have hd : 0 < v x - u x := by linarith
      refine ⟨(x, (y - u x) / (v x - u x)), ⟨hx, div_pos (by linarith) hd, ?_⟩, ?_⟩
      · rw [div_lt_one hd]
        linarith
      · simp only [Prod.mk.injEq, true_and]
        rw [div_mul_cancel₀ _ hd.ne']
        ring
    · rintro ⟨⟨x', t⟩, ⟨hx, ht₀, ht₁⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hd := huv x' hx
      refine ⟨hx, ?_, ?_⟩
      · nlinarith
      · nlinarith
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

/-- 連続な2曲線で挟まれた a < x < b の部分は有界。 -/
theorem isBounded_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (a b : ℝ) :
    Bornology.IsBounded (regionBetween u v (Set.Ioo a b)) := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hv.continuousOn
  refine ((Metric.isBounded_Icc a b).prod (Metric.isBounded_Icc (-C₁) C₂)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩
  have hx' := Set.Ioo_subset_Icc_self hx
  have e₁ := hC₁ x hx'
  have e₂ := hC₂ x hx'
  rw [Real.norm_eq_abs, abs_le] at e₁ e₂
  exact Set.mk_mem_prod hx' ⟨by linarith, by linarith⟩

/-- S 上の点を除いた集合で p を含む連結成分は，p を含む領域 R（連続な2曲線 y = u(x)，y = v(x) で
挟まれた a < x < b の部分）に一致する。ただし R は S と交わらず，R に境界を加えた部分のうち R に
入らない点はすべて S 上にあるとする。 -/
theorem connectedComponentIn_eq_regionBetween {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    {p : ℝ × ℝ} (hp : p ∈ regionBetween u v (Set.Ioo a b)) :
    connectedComponentIn Sᶜ p = regionBetween u v (Set.Ioo a b) := by
  let K : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Icc a b ∧ q.2 ∈ Set.Icc (u q.1) (v q.1)}
  have hRo : IsOpen (regionBetween u v (Set.Ioo a b)) :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt (hu.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (hv.comp continuous_fst)))
  have hKc : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hu.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hv.comp continuous_fst)))
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hRo hKc.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 fun q hq ↦
        ⟨Set.Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩)
      (fun q hq ↦ by
        by_cases hqK : q ∈ K
        · exact Or.inl (hKS q hqK.1 hqK.2 (connectedComponentIn_subset _ _ hq))
        · exact Or.inr hqK)
      ⟨p, mem_connectedComponentIn (hRS hp), hp⟩
  · exact (isPreconnected_regionBetween hu hv huv).subset_connectedComponentIn hp hRS

/-- S 上にない点 p から伸びる半直線 {p + tv | t ≥ 0}（v ≠ 0）が S と交わらなければ，S 上の点を
除いた集合で p を含む連結成分は有界でない。 -/
theorem not_isBounded_of_ray {S : Set (ℝ × ℝ)} {p v : ℝ × ℝ} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → (p.1 + t * v.1, p.2 + t * v.2) ∉ S) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  intro hb
  have hray (t : ℝ) : p + t • v = (p.1 + t * v.1, p.2 + t * v.2) := by ext <;> simp
  have hsub : (fun t : ℝ ↦ p + t • v) '' Set.Ici 0 ⊆ connectedComponentIn Sᶜ p := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_Ici.image _ (by fun_prop)
    · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩
      change p + t • v ∉ S
      rw [hray]
      exact h t ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hp : ‖p‖ ≤ C := by simpa using hC _ ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩
  have ht : 0 ≤ (C + ‖p‖ + 1) / ‖v‖ := div_nonneg (by linarith [norm_nonneg p]) hv'.le
  have h₁ := hC _ ⟨_, ht, rfl⟩
  have h₂ := norm_sub_le (p + ((C + ‖p‖ + 1) / ‖v‖) • v) p
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hv'.ne'] at h₂
  linarith

/-- 直線 ℓ: y = -1/4 と曲線で囲まれる部分は，-√2/2 < x < √2/2 で -1/4 < y < f(x) の部分。 -/
theorem enclosed_ℓ :
    enclosed {X | X.2 = -1 / 4} =
      regionBetween (fun _ ↦ -1 / 4) f (Set.Ioo (-(√2 / 2)) (√2 / 2)) := by
  have hr := sqrt_two_div_two_pos
  ext ⟨x, y⟩
  simp only [enclosed, regionBetween, Set.mem_ofPred_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hpc, hb⟩
    by_contra hR
    have hc : y ≠ f x := fun h ↦ hpc (Or.inl h)
    have hl : y ≠ -1 / 4 := fun h ↦ hpc (Or.inr h)
    rcases lt_or_gt_of_ne hl with hl | hl
    · -- 直線より下（曲線より下）：下向きの半直線
      refine not_isBounded_of_ray (v := (0, -1)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · change y + -t = f x at hq
        linarith [neg_quarter_le_f x]
      · change y + -t = -1 / 4 at hq
        linarith
    rcases lt_or_gt_of_ne hc with hc | hc
    · -- -1/4 < y < f(x) で |x| ≥ √2/2：外向きの水平な半直線
      have hx : x ≤ -(√2 / 2) ∨ √2 / 2 ≤ x := by
        by_contra hx
        push Not at hx
        exact hR ⟨hx, hl, hc⟩
      rcases hx with hx | hx
      · have hx' : x < -(√2 / 2) := lt_of_le_of_ne hx fun h ↦ by
          rw [h, f_neg_sqrt_two_div_two] at hc
          linarith
        refine not_isBounded_of_ray (v := (-1, 0)) (by simp) (fun t ht hq ↦ ?_) hb
        simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
        rcases hq with hq | hq
        · change y = f (x + -t) at hq
          have : f x ≤ f (x + -t) :=
            strictAntiOn_Iic.antitoneOn (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 hx'.le)
              (by linarith)
          linarith
        · change y = -1 / 4 at hq
          linarith
      · have hx' : √2 / 2 < x := lt_of_le_of_ne hx fun h ↦ by
          rw [← h, f_sqrt_two_div_two] at hc
          linarith
        refine not_isBounded_of_ray (v := (1, 0)) (by simp) (fun t ht hq ↦ ?_) hb
        simp only [mul_zero, add_zero, mul_one] at hq
        rcases hq with hq | hq
        · change y = f (x + t) at hq
          have : f x ≤ f (x + t) :=
            strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 hx'.le) (Set.mem_Ici.2 (by linarith))
              (by linarith)
          linarith
        · change y = -1 / 4 at hq
          linarith
    · -- 曲線より上（直線より上）：上向きの半直線
      refine not_isBounded_of_ray (v := (0, 1)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with hq | hq
      · change y + t = f x at hq
        linarith
      · change y + t = -1 / 4 at hq
        linarith
  · intro hp
    have hRS : regionBetween (fun _ ↦ -1 / 4) f (Set.Ioo (-(√2 / 2)) (√2 / 2)) ⊆
        (curve ∪ {X | X.2 = -1 / 4})ᶜ := by
      rintro ⟨a, b⟩ ⟨_, h₁, h₂⟩ (h | h)
      · change b = f a at h
        exact absurd h h₂.ne
      · change b = -1 / 4 at h
        exact absurd h h₁.ne'
    have hp' : (x, y) ∈ regionBetween (fun _ ↦ -1 / 4) f (Set.Ioo (-(√2 / 2)) (√2 / 2)) := hp
    refine ⟨hRS hp', ?_⟩
    rw [connectedComponentIn_eq_regionBetween continuous_const continuous_f ?_ hRS ?_ hp']
    · exact isBounded_regionBetween continuous_const continuous_f _ _
    · rintro a ⟨ha₁, ha₂⟩
      have : a ^ 2 < 1 / 2 := by nlinarith [sq_sqrt_two_div_two]
      nlinarith [f_add_quarter a, mul_pos (by linarith : (0 : ℝ) < 1 / 2 - a ^ 2)
        (by linarith : (0 : ℝ) < 1 / 2 - a ^ 2)]
    · rintro ⟨a, b⟩ ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ hq
      have hc : b ≠ f a := fun h ↦ hq (Or.inl h)
      have hl : b ≠ -1 / 4 := fun h ↦ hq (Or.inr h)
      have hb₁' : -1 / 4 < b := lt_of_le_of_ne hb₁ hl.symm
      have hb₂' : b < f a := lt_of_le_of_ne hb₂ hc
      refine ⟨⟨lt_of_le_of_ne ha₁ ?_, lt_of_le_of_ne ha₂ ?_⟩, hb₁', hb₂'⟩
      · rintro h
        change -(√2 / 2) = a at h
        rw [← h, f_neg_sqrt_two_div_two] at hb₂'
        linarith
      · rintro rfl
        rw [f_sqrt_two_div_two] at hb₂'
        linarith

/-- α > 1 のとき，直線 m: y = f(α) と曲線で囲まれる部分は，-α < x < α で f(x) < y < f(α) の
部分。 -/
theorem enclosed_m {α : ℝ} (hα : 1 < α) :
    enclosed {X | X.2 = f α} = regionBetween f (fun _ ↦ f α) (Set.Ioo (-α) α) := by
  have hr1 := sqrt_two_div_two_lt_one
  ext ⟨x, y⟩
  simp only [enclosed, regionBetween, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hpc, hb⟩
    by_contra hR
    have hc : y ≠ f x := fun h ↦ hpc (Or.inl h)
    have hl : y ≠ f α := fun h ↦ hpc (Or.inr h)
    rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hl with hl | hl
    · -- 曲線と直線より下：下向きの半直線
      refine not_isBounded_of_ray (v := (0, -1)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with hq | hq
      · change y + -t = f x at hq
        linarith
      · change y + -t = f α at hq
        linarith
    · -- f(α) < y < f(x) で |x| > α：外向きの水平な半直線
      have hx : x ∉ Set.Ioo (-α) α := fun h ↦ by linarith [(f_lt_f_iff hα x).2 h]
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with hx | hx
      · refine not_isBounded_of_ray (v := (-1, 0)) (by simp) (fun t ht hq ↦ ?_) hb
        simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
        rcases hq with hq | hq
        · change y = f (x + -t) at hq
          have : f x ≤ f (x + -t) :=
            strictAntiOn_Iic.antitoneOn (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 (by linarith))
              (by linarith)
          linarith
        · change y = f α at hq
          linarith
      · refine not_isBounded_of_ray (v := (1, 0)) (by simp) (fun t ht hq ↦ ?_) hb
        simp only [mul_zero, add_zero, mul_one] at hq
        rcases hq with hq | hq
        · change y = f (x + t) at hq
          have : f x ≤ f (x + t) :=
            strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
              (by linarith)
          linarith
        · change y = f α at hq
          linarith
    · -- f(x) < y < f(α)：-α < x < α だから囲まれた部分に入る
      exact hR ⟨(f_lt_f_iff hα x).1 (hc.trans hl), hc, hl⟩
    · -- 曲線と直線より上：上向きの半直線
      refine not_isBounded_of_ray (v := (0, 1)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with hq | hq
      · change y + t = f x at hq
        linarith
      · change y + t = f α at hq
        linarith
  · intro hp
    have hRS : regionBetween f (fun _ ↦ f α) (Set.Ioo (-α) α) ⊆ (curve ∪ {X | X.2 = f α})ᶜ := by
      rintro ⟨a, b⟩ ⟨_, h₁, h₂⟩ (h | h)
      · change b = f a at h
        exact absurd h h₁.ne'
      · change b = f α at h
        exact absurd h h₂.ne
    have hp' : (x, y) ∈ regionBetween f (fun _ ↦ f α) (Set.Ioo (-α) α) := hp
    refine ⟨hRS hp', ?_⟩
    rw [connectedComponentIn_eq_regionBetween continuous_f continuous_const ?_ hRS ?_ hp']
    · exact isBounded_regionBetween continuous_f continuous_const _ _
    · exact fun a ha ↦ (f_lt_f_iff hα a).2 ha
    · rintro ⟨a, b⟩ ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ hq
      have hc : b ≠ f a := fun h ↦ hq (Or.inl h)
      have hl : b ≠ f α := fun h ↦ hq (Or.inr h)
      have hb₁' : f a < b := lt_of_le_of_ne hb₁ hc.symm
      have hb₂' : b < f α := lt_of_le_of_ne hb₂ hl
      refine ⟨⟨lt_of_le_of_ne ha₁ ?_, lt_of_le_of_ne ha₂ ?_⟩, hb₁', hb₂'⟩
      · rintro h
        change -α = a at h
        rw [← h, f_neg] at hb₁'
        linarith
      · rintro rfl
        linarith

/-- 連続な2曲線 y = u(x)，y = v(x)（a < x < b で u ≤ v）で挟まれた a < x < b の部分の面積は
∫_a^b (v(x) - u(x)) dx。 -/
theorem area_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {a b : ℝ}
    (hab : a ≤ b) (huv : ∀ x ∈ Set.Ioo a b, u x ≤ v x) :
    (volume (regionBetween u v (Set.Ioo a b))).toReal = ∫ x in a..b, (v x - u x) := by
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_integral
    (hu.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    (hv.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) measurableSet_Ioo huv]
  simp only [Pi.sub_apply]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      sub_nonneg.2 (huv x hx)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

/-- ∫_{-√2/2}^{√2/2} (f(x) + 1/4) dx = 2√2/15。 -/
theorem integral_S : ∫ x in -(√2 / 2)..√2 / 2, (f x - -1 / 4) = 2 * √2 / 15 := by
  have e : (fun x ↦ f x - -1 / 4) = fun x ↦ x ^ 4 - x ^ 2 + 1 / 4 := by
    funext x
    unfold f
    ring
  rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  linear_combination (2 * (√2 / 2) ^ 3 / 5 - 7 * (√2 / 2) / 15) * sq_sqrt_two_div_two

/-- c = f(α) のとき ∫_{-α}^{α} (c - f(x)) dx = 2(cα - α⁵/5 + α³/3) = (4/15)α³(6α² - 5)。 -/
theorem integral_T (α : ℝ) : ∫ x in -α..α, (f α - f x) = 4 / 15 * α ^ 3 * (6 * α ^ 2 - 5) := by
  have e : (fun x ↦ f α - f x) = fun x ↦ f α - (x ^ 4 - x ^ 2) := by
    funext x
    rfl
  rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  unfold f
  ring

/-- (3) 直線 ℓ と曲線で囲まれる部分の面積 S，直線 m と曲線で囲まれる部分の面積 T について，
T/S > √2 が成り立つ。 -/
theorem part3 (ℓ m : Set (ℝ × ℝ)) (hℓ : IsDoubleTangent ℓ) (hm : IsSecant ℓ m) :
    √2 < area m / area ℓ := by
  obtain rfl := (part2 ℓ).1 hℓ
  obtain ⟨hne, hcard, c, rfl⟩ := hm
  -- m: y = c は c > 0 で，共有点の x 座標を ±α（α > 1）とおくと c = f(α)
  have hc : 0 < c := pos_of_encard_eq_two (fun h ↦ hne (by rw [h])) hcard
  obtain ⟨α, hα, rfl⟩ := exists_gt_one_f_eq hc
  have hr := sqrt_two_div_two_pos
  -- S = 2√2/15，T = (4/15)α³(6α² - 5)
  have hS : area {X | X.2 = -1 / 4} = 2 * √2 / 15 := by
    rw [area, enclosed_ℓ, area_regionBetween continuous_const continuous_f (by linarith)
      (fun x _ ↦ neg_quarter_le_f x), integral_S]
  have hT : area {X | X.2 = f α} = 4 / 15 * α ^ 3 * (6 * α ^ 2 - 5) := by
    rw [area, enclosed_m hα, area_regionBetween continuous_f continuous_const (by linarith)
      (fun x hx ↦ ((f_lt_f_iff hα x).2 hx).le), integral_T]
  -- T/S = √2 α³(6α² - 5) > √2（α > 1 より α³ > 1，6α² - 5 > 1）
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h₁ : 1 < α ^ 3 := one_lt_pow₀ hα (by norm_num)
  have h₂ : 1 < 6 * α ^ 2 - 5 := by nlinarith
  have h₃ : 1 < α ^ 3 * (6 * α ^ 2 - 5) := by nlinarith
  rw [hS, hT, lt_div_iff₀ (by positivity)]
  nlinarith

namespace Alt.LowerBound

/-- -1 < x < 1 では f(x) = x²(x² - 1) ≤ 0。 -/
theorem f_nonpos {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : f x ≤ 0 := by
  have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  unfold f
  nlinarith [sq_nonneg x]

/-- ∫_{-1}^{1} (c - f(x)) dx = 2c + ∫_{-1}^{1} (x² - x⁴) dx = 2c + 4/15。 -/
theorem integral_lower (c : ℝ) : ∫ x in (-1 : ℝ)..1, (c - f x) = 2 * c + 4 / 15 := by
  have e : (fun x ↦ c - f x) = fun x ↦ c - (x ^ 4 - x ^ 2) := by
    funext x
    rfl
  rw [e, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- c > 0 のとき，-1 ≤ x ≤ 1 の範囲はすべて T の積分範囲に含まれるから，
T ≥ ∫_{-1}^{1} (c - f(x)) dx = 2c + 4/15。 -/
theorem lower_le_area {α : ℝ} (hα : 1 < α) :
    2 * f α + 4 / 15 ≤ area {X | X.2 = f α} := by
  have hc : 0 < f α := by
    have h := f_sub_f α 1
    rw [show f 1 = 0 by norm_num [f], sub_zero] at h
    rw [h]
    exact mul_pos (by nlinarith) (by nlinarith)
  have hsub : regionBetween f (fun _ ↦ f α) (Set.Ioo (-1) 1) ⊆
      regionBetween f (fun _ ↦ f α) (Set.Ioo (-α) α) := by
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, h₁, h₂⟩
  rw [area, enclosed_m hα, ← integral_lower, ← area_regionBetween continuous_f continuous_const
    (by norm_num) fun x hx ↦ (f_nonpos hx).trans hc.le]
  exact ENNReal.toReal_mono
    (isBounded_regionBetween continuous_f continuous_const _ _).measure_lt_top.ne
    (measure_mono hsub)

/-- (3) 別解（面積の下からの評価）：直線 ℓ と曲線で囲まれる部分の面積 S，直線 m と曲線で囲まれる
部分の面積 T について，T/S > √2 が成り立つ。 -/
theorem part3 (ℓ m : Set (ℝ × ℝ)) (hℓ : IsDoubleTangent ℓ) (hm : IsSecant ℓ m) :
    √2 < area m / area ℓ := by
  obtain rfl := (part2 ℓ).1 hℓ
  obtain ⟨hne, hcard, c, rfl⟩ := hm
  have hc : 0 < c := pos_of_encard_eq_two (fun h ↦ hne (by rw [h])) hcard
  obtain ⟨α, hα, rfl⟩ := exists_gt_one_f_eq hc
  have hr := sqrt_two_div_two_pos
  have hS : area {X | X.2 = -1 / 4} = 2 * √2 / 15 := by
    rw [area, enclosed_ℓ, area_regionBetween continuous_const continuous_f (by linarith)
      (fun x _ ↦ neg_quarter_le_f x), integral_S]
  -- T ≥ 2c + 4/15 > 4/15 = √2 S
  have hT := lower_le_area hα
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hS, lt_div_iff₀ (by positivity)]
  nlinarith

end Alt.LowerBound

end NyushiMath.Tohoku.Y2026.Humanities.Problem04
