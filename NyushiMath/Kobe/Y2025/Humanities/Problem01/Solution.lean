module

public import Mathlib
import NyushiMath.Lib.Cubic
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.LocalExtremum

/-!
# 神戸大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Humanities.Problem01

/-- 関数 f(x) = 2x³ + ax² - 1。(1) で方程式 f(x) = 0 の解を複素数の範囲で求めるため，実数でも
複素数でも使えるように環 R 上で定義する。 -/
def f {R : Type*} [CommRing R] (a x : R) : R := 2 * x ^ 3 + a * x ^ 2 - 1

/-- a = 3 のとき，f(x) = 2x³ + 3x² - 1 = (x + 1)²(2x - 1)。 -/
theorem f_three_eq {R : Type*} [CommRing R] (x : R) : f 3 x = (x + 1) ^ 2 * (2 * x - 1) := by
  unfold f
  ring

/-- f(-1) = 0 ⇔ a = 3（f(-1) = -2 + a - 1）。 -/
theorem f_neg_one_eq_zero_iff (a : ℝ) : f a (-1) = 0 ↔ a = 3 := by
  unfold f
  constructor <;> intro h <;> linarith

/-- a = 3 のとき，方程式 f(x) = 0 の解は x = -1，1/2（(x + 1)²(2x - 1) = 0）。 -/
theorem f_three_eq_zero_iff (z : ℂ) : f 3 z = 0 ↔ z = -1 ∨ z = 1 / 2 := by
  rw [f_three_eq, mul_eq_zero, pow_eq_zero_iff two_ne_zero, add_eq_zero_iff_eq_neg, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linear_combination h / 2)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [h]; norm_num)

/-- (1) 方程式 f(x) = 0 が x = -1 を解にもつのは a = 3 のときに限り，そのとき（前半の答えを
代入）方程式 f(x) = 0 の解は（複素数の範囲で）x = -1，1/2 である。 -/
theorem part1 :
    (∀ a : ℝ, f a (-1) = 0 ↔ a = 3) ∧ {z : ℂ | f 3 z = 0} = {-1, 1 / 2} := by
  refine ⟨f_neg_one_eq_zero_iff, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact f_three_eq_zero_iff z

/-- f'(x) = 6x² + 2ax。 -/
theorem hasDerivAt_f (a x : ℝ) : HasDerivAt (f a) (6 * x ^ 2 + 2 * a * x) x := by
  have h := (((hasDerivAt_pow 3 x).const_mul 2).add ((hasDerivAt_pow 2 x).const_mul a)).sub_const 1
  convert h using 1
  · ext y
    simp [f]
  · simp
    ring

/-- f'(x) = 6x(x + a/3)。 -/
theorem deriv_f (a x : ℝ) : deriv (f a) x = 6 * x * (x + a / 3) := by
  rw [(hasDerivAt_f a x).deriv]
  ring

/-- f'(x) = 0 となるのは x = 0，-a/3。 -/
theorem deriv_f_eq_zero_iff (a x : ℝ) : deriv (f a) x = 0 ↔ x = 0 ∨ x = -a / 3 := by
  rw [deriv_f]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- f は連続。 -/
theorem continuous_f (a : ℝ) : Continuous (f a) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_f a x).continuousAt

/-- f(0) = -1。 -/
theorem f_zero (a : ℝ) : f a 0 = -1 := by
  unfold f
  ring

/-- a ≥ 0 のとき，x < -a/3 で f'(x) > 0 だから，f は x ≤ -a/3 で増加する。 -/
theorem strictMonoOn_Iic_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    StrictMonoOn (f a) (Set.Iic (-a / 3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_f a).continuousOn
  intro x hx
  rw [interior_Iic, Set.mem_Iio] at hx
  rw [deriv_f]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- -a/3 < x < 0 で f'(x) < 0 だから，f は -a/3 ≤ x ≤ 0 で減少する（a ≥ 0 の場合に使う）。 -/
theorem strictAntiOn_Icc_neg_div_three_zero (a : ℝ) : StrictAntiOn (f a) (Set.Icc (-a / 3) 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_f a).continuousOn
  intro x hx
  rw [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- a ≥ 0 のとき，x > 0 で f'(x) > 0 だから，f は x ≥ 0 で増加する。 -/
theorem strictMonoOn_Ici_of_nonneg {a : ℝ} (ha : 0 ≤ a) : StrictMonoOn (f a) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_f a).continuousOn
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_f]
  exact mul_pos (by linarith) (by linarith)

/-- a > 0 のとき，f は x = -a/3 で極大（x ≤ -a/3 で増加，-a/3 ≤ x ≤ 0 で減少）。 -/
theorem isLocalMax_neg_div_three {a : ℝ} (ha : 0 < a) : IsLocalMax (f a) (-a / 3) :=
  isLocalMax_of_mono_anti (by linarith : -a / 3 - 1 < -a / 3) (by linarith : -a / 3 < 0)
    ((strictMonoOn_Iic_of_nonneg ha.le).monotoneOn.mono fun _ hy ↦ hy.2)
    ((strictAntiOn_Icc_neg_div_three_zero a).antitoneOn.mono fun _ hy ↦ ⟨hy.1, hy.2.le⟩)

/-- a > 0 のとき，f は x = 0 で極小（-a/3 ≤ x ≤ 0 で減少，x ≥ 0 で増加）。 -/
theorem isLocalMin_zero {a : ℝ} (ha : 0 < a) : IsLocalMin (f a) 0 :=
  isLocalMin_of_anti_mono (by linarith : -a / 3 < 0) one_pos
    ((strictAntiOn_Icc_neg_div_three_zero a).antitoneOn.mono fun _ hy ↦ ⟨hy.1.le, hy.2⟩)
    ((strictMonoOn_Ici_of_nonneg ha.le).monotoneOn.mono fun _ hy ↦ hy.1)

/-- a ≥ 0 のとき，f は x = 0 で極大でない（x > 0 で f(x) > f(0)）。 -/
theorem not_isLocalMax_zero {a : ℝ} (ha : 0 ≤ a) : ¬IsLocalMax (f a) 0 :=
  NyushiMath.not_isLocalMax_of_right (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦
    strictMonoOn_Ici_of_nonneg ha (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy.le) hy)

/-- a > 0 のとき，f は x = -a/3 で極小でない（-a/3 < x < 0 で f(x) < f(-a/3)）。 -/
theorem not_isLocalMin_neg_div_three {a : ℝ} (ha : 0 < a) : ¬IsLocalMin (f a) (-a / 3) :=
  NyushiMath.not_isLocalMin_of_strictAntiOn ⟨le_rfl, by linarith⟩
    (strictAntiOn_Icc_neg_div_three_zero a)

/-- (2) a = 3（(1) の答えを代入）のとき，f が極大値をとるのは x = -1 のときだけで極大値は 0，
極小値をとるのは x = 0 のときだけで極小値は -1。 -/
theorem part2 :
    {x : ℝ | IsLocalMax (f 3) x} = {-1} ∧ {x : ℝ | IsLocalMin (f 3) x} = {0} ∧
      f (3 : ℝ) (-1) = 0 ∧ f (3 : ℝ) 0 = -1 := by
  have e : -(3 : ℝ) / 3 = -1 := by norm_num
  have ha : (0 : ℝ) < 3 := by norm_num
  refine ⟨?_, ?_, by norm_num [f], f_zero 3⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases (deriv_f_eq_zero_iff 3 x).1 h.deriv_eq_zero with rfl | rfl
      · exact absurd h (not_isLocalMax_zero ha.le)
      · exact e
    · rintro rfl
      exact e ▸ isLocalMax_neg_div_three ha
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases (deriv_f_eq_zero_iff 3 x).1 h.deriv_eq_zero with rfl | rfl
      · rfl
      · exact absurd h (not_isLocalMin_neg_div_three ha)
    · rintro rfl
      exact isLocalMin_zero ha

/-- (3) 方程式 f(x) = 0 が異なる3つの実数解をもつのは a > 3 のときである。 -/
theorem part3 (a : ℝ) : {x : ℝ | f a x = 0}.encard = 3 ↔ 3 < a := by
  have hS : {x : ℝ | f a x = 0} = {x : ℝ | 2 * x ^ 3 + a * x ^ 2 + 0 * x + -1 = 0} := by
    ext x
    simp only [f, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linear_combination h
  rw [hS]
  -- f'(x) = 6x(x + a/3) = 0 の解は x = 0，-a/3 で，極値の積は f(0)f(-a/3) = -(a³/27 - 1)。
  rcases lt_trichotomy a 0 with ha | rfl | ha
  -- a < 0 なら極値の積は正。
  · rw [NyushiMath.encard_cubic_eq_zero_eq_three_iff two_ne_zero (α := 0) (β := -a / 3)
      (by linarith) (by ring) (by ring)]
    have : a ^ 3 < 0 := Odd.pow_neg (by decide) ha
    constructor <;> intro h <;> nlinarith
  -- a = 0 なら f'(x) = 6x² ≧ 0 で f は単調増加なので，解は1個。
  · rw [NyushiMath.encard_cubic_eq_zero_of_discrim_nonpos two_ne_zero (by norm_num)]
    norm_num
  -- a > 0 なら極値の積が負 ⟺ 極大値 f(-a/3) = a³/27 - 1 > 0 ⟺ a > 3。
  · rw [NyushiMath.encard_cubic_eq_zero_eq_three_iff two_ne_zero (α := -a / 3) (β := 0)
      (by linarith) (by ring) (by ring)]
    constructor
    · intro h
      by_contra! h'
      have : a ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ ha.le h' 3
      nlinarith
    · intro h
      have : 3 ^ 3 < a ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      nlinarith

namespace Alt.Separation

open Set

/-- x = 0 は解でない（f(0) = -1）ので，f(x) = 0 ⇔ x ≠ 0 かつ a = 1/x² - 2x（定数 a を分離する）。 -/
theorem f_eq_zero_iff {a x : ℝ} : f a x = 0 ↔ x ≠ 0 ∧ a = 1 / x ^ 2 - 2 * x := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      rw [f_zero] at h
      norm_num at h
    refine ⟨hx, ?_⟩
    unfold f at h
    field_simp
    linarith
  · rintro ⟨hx, rfl⟩
    unfold f
    field_simp
    ring

/-- g(x) = 1/x² - 2x の導関数は，x ≠ 0 で g'(x) = -2(x³ + 1)/x³。 -/
theorem hasDerivAt_g {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2 - 2 * x) (-2 * (x ^ 3 + 1) / x ^ 3) x := by
  have h := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).sub ((hasDerivAt_id x).const_mul 2)
  convert h using 1
  · ext y
    simp [one_div]
  · field_simp
    ring

/-- g(x) = 1/x² - 2x は x = 0 を含まない集合の上で連続。 -/
theorem continuousOn_g {s : Set ℝ} (hs : ∀ x ∈ s, x ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ 1 / x ^ 2 - 2 * x) s :=
  fun x hx ↦ (hasDerivAt_g (hs x hx)).continuousAt.continuousWithinAt

/-- x < -1 で g'(x) < 0 だから，g は x ≤ -1 で減少する。 -/
theorem strictAntiOn_Iic : StrictAntiOn (fun x : ℝ ↦ 1 / x ^ 2 - 2 * x) (Iic (-1)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _)
    (continuousOn_g fun x hx ↦ by rw [mem_Iic] at hx; linarith)
  intro x hx
  rw [interior_Iic, mem_Iio] at hx
  have h3 : x ^ 3 < -1 := by nlinarith [sq_nonneg x, sq_nonneg (x + 1)]
  rw [(hasDerivAt_g (by linarith)).deriv]
  exact div_neg_of_pos_of_neg (by linarith) (by linarith)

/-- -1 < x < 0 で g'(x) > 0 だから，g は -1 ≤ x < 0 で増加する。 -/
theorem strictMonoOn_Ico : StrictMonoOn (fun x : ℝ ↦ 1 / x ^ 2 - 2 * x) (Ico (-1) 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (continuousOn_g fun x hx ↦ hx.2.ne)
  intro x hx
  rw [interior_Ico, mem_Ioo] at hx
  have h3 : x ^ 3 < 0 := Odd.pow_neg (by decide) hx.2
  have h3' : -1 < x ^ 3 := by nlinarith [sq_nonneg x, sq_nonneg (x + 1)]
  rw [(hasDerivAt_g hx.2.ne).deriv]
  exact div_pos_of_neg_of_neg (by linarith) h3

/-- x > 0 で g'(x) < 0 だから，g は x > 0 で減少する。 -/
theorem strictAntiOn_Ioi : StrictAntiOn (fun x : ℝ ↦ 1 / x ^ 2 - 2 * x) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (continuousOn_g fun x hx ↦ (mem_Ioi.1 hx).ne')
  intro x hx
  rw [interior_Ioi, mem_Ioi] at hx
  have h3 : 0 < x ^ 3 := pow_pos hx 3
  rw [(hasDerivAt_g hx.ne').deriv]
  exact div_neg_of_neg_of_pos (by linarith) h3

/-- x < 0 では g(x) ≥ g(-1) = 3 で，等号は x = -1 のときだけ（x = -1 で極小）。 -/
theorem three_lt_of_neg {x : ℝ} (hx : x < 0) (hx1 : x ≠ -1) : 3 < 1 / x ^ 2 - 2 * x := by
  have e : (3 : ℝ) = 1 / (-1) ^ 2 - 2 * (-1) := by norm_num
  rw [e]
  exact NyushiMath.lt_of_strictAntiOn_of_strictMonoOn (D := Iio 0)
    (strictAntiOn_Iic.mono fun _ h ↦ h.2) (strictMonoOn_Ico.mono fun _ h ↦ ⟨h.2, h.1⟩)
    (mem_Iio.2 (by norm_num)) hx hx1

/-- a ≤ 3 のとき，直線 y = a と曲線 y = g(x) の共有点は高々2個。x < 0 の共有点は a = 3 の
ときの x = -1 だけで，x > 0 では g は減少するから共有点は高々1個。 -/
theorem encard_le_two_of_le {a : ℝ} (ha : a ≤ 3) : {x : ℝ | f a x = 0}.encard ≤ 2 := by
  have hsub : {x : ℝ | f a x = 0} ⊆ insert (-1) {x : ℝ | 0 < x ∧ f a x = 0} := by
    intro x hx
    obtain ⟨hx0, rfl⟩ := f_eq_zero_iff.1 hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · by_contra hne
      have := three_lt_of_neg h fun e ↦ hne (Or.inl e)
      linarith
    · exact Or.inr ⟨h, hx⟩
  have hone : {x : ℝ | 0 < x ∧ f a x = 0}.encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    intro x y hx hy
    obtain ⟨-, hx'⟩ := f_eq_zero_iff.1 hx.2
    obtain ⟨-, hy'⟩ := f_eq_zero_iff.1 hy.2
    exact strictAntiOn_Ioi.injOn hx.1 hy.1 (hx'.symm.trans hy')
  calc {x : ℝ | f a x = 0}.encard
      ≤ (insert (-1) {x : ℝ | 0 < x ∧ f a x = 0}).encard := Set.encard_le_encard hsub
    _ ≤ {x : ℝ | 0 < x ∧ f a x = 0}.encard + 1 := Set.encard_insert_le _ _
    _ ≤ 1 + 1 := by gcongr
    _ = 2 := by norm_num

/-- a > 3 のとき，直線 y = a と曲線 y = g(x) は x < -1，-1 < x < 0，x > 0 でそれぞれ1回ずつ，
ちょうど3個の共有点をもつ。 -/
theorem encard_eq_three_of_lt {a : ℝ} (ha : 3 < a) : {x : ℝ | f a x = 0}.encard = 3 := by
  have hpos : 0 < a := by linarith
  have hg₁ : (1 : ℝ) / (-1) ^ 2 - 2 * (-1) < a := by norm_num; linarith
  -- 中間値の定理で各区間に共有点をとる
  have hl : a ≤ 1 / (-a) ^ 2 - 2 * (-a) := by
    have : 0 < 1 / (-a) ^ 2 := by rw [neg_sq]; positivity
    linarith
  have hm : a ≤ 1 / (-1 / a) ^ 2 - 2 * (-1 / a) := by
    have e : 1 / (-1 / a) ^ 2 - 2 * (-1 / a) = a ^ 2 + 2 / a := by field_simp; ring
    have : 0 < 2 / a := by positivity
    rw [e]
    nlinarith [mul_pos hpos (by linarith : (0 : ℝ) < a - 1)]
  have hr : a ≤ 1 / (1 / a) ^ 2 - 2 * (1 / a) := by
    have e : 1 / (1 / a) ^ 2 - 2 * (1 / a) = a ^ 2 - 2 / a := by field_simp
    have : 2 / a < 1 := by rw [div_lt_one hpos]; linarith
    rw [e]
    nlinarith [mul_pos hpos (by linarith : (0 : ℝ) < a - 2)]
  have hinv : 0 < 1 / a := by positivity
  have hinv' : 1 / a < 1 := by rw [div_lt_one hpos]; linarith
  obtain ⟨x₁, hx₁, h₁⟩ : a ∈ (fun x : ℝ ↦ 1 / x ^ 2 - 2 * x) '' Icc (-a) (-1) :=
    intermediate_value_Icc' (by linarith)
      (continuousOn_g fun x hx ↦ by rw [mem_Icc] at hx; linarith) ⟨hg₁.le, hl⟩
  obtain ⟨x₂, hx₂, h₂⟩ : a ∈ (fun x : ℝ ↦ 1 / x ^ 2 - 2 * x) '' Icc (-1) (-1 / a) :=
    intermediate_value_Icc (by rw [neg_div]; linarith)
      (continuousOn_g fun x hx ↦ by rw [mem_Icc, neg_div] at hx; linarith) ⟨hg₁.le, hm⟩
  obtain ⟨x₃, hx₃, h₃⟩ : a ∈ (fun x : ℝ ↦ 1 / x ^ 2 - 2 * x) '' Icc (1 / a) 1 :=
    intermediate_value_Icc' hinv'.le
      (continuousOn_g fun x hx ↦ by rw [mem_Icc] at hx; linarith) ⟨by norm_num; linarith, hr⟩
  simp only at h₁ h₂ h₃
  -- g(-1) = 3 < a なので x₁，x₂ は -1 でない
  have h₁' : x₁ < -1 := lt_of_le_of_ne hx₁.2 fun h ↦ by rw [h] at h₁; linarith
  have h₂' : -1 < x₂ := lt_of_le_of_ne hx₂.1 fun h ↦ by rw [← h] at h₂; linarith
  have h₂'' : x₂ < 0 := by have := hx₂.2; rw [neg_div] at this; linarith
  have h₃' : 0 < x₃ := by linarith [hx₃.1]
  rw [Set.encard_eq_three]
  refine ⟨x₁, x₂, x₃, (by linarith : x₁ < x₂).ne, (by linarith : x₁ < x₃).ne,
    (by linarith : x₂ < x₃).ne, ?_⟩
  -- 各区間で g は単調なので，共有点はそれぞれ1個
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    obtain ⟨hx0, hxa⟩ := f_eq_zero_iff.1 hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · rcases le_total x (-1) with h' | h'
      · exact Or.inl (strictAntiOn_Iic.injOn h' h₁'.le (hxa.symm.trans h₁.symm))
      · exact Or.inr (Or.inl (strictMonoOn_Ico.injOn ⟨h', h⟩ ⟨h₂'.le, h₂''⟩
          (hxa.symm.trans h₂.symm)))
    · exact Or.inr (Or.inr (strictAntiOn_Ioi.injOn h h₃' (hxa.symm.trans h₃.symm)))
  · rintro (rfl | rfl | rfl)
    · exact f_eq_zero_iff.2 ⟨by linarith, h₁.symm⟩
    · exact f_eq_zero_iff.2 ⟨h₂''.ne, h₂.symm⟩
    · exact f_eq_zero_iff.2 ⟨h₃'.ne', h₃.symm⟩

/-- (3) 別解（定数分離）：方程式 f(x) = 0 が異なる3つの実数解をもつのは a > 3 のときである。 -/
theorem part3 (a : ℝ) : {x : ℝ | f a x = 0}.encard = 3 ↔ 3 < a := by
  constructor
  · intro h
    by_contra ha
    have := encard_le_two_of_le (not_lt.1 ha)
    rw [h] at this
    norm_num at this
  · exact encard_eq_three_of_lt

end Alt.Separation

end NyushiMath.Kobe.Y2025.Humanities.Problem01
