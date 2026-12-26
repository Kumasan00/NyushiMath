module

public import Mathlib
import NyushiMath.Lib.Graph
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.Quadratic

/-!
# 神戸大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem01

open Filter

/-- 関数 f(x) = |x³ - x|。 -/
def f (x : ℝ) : ℝ := |x ^ 3 - x|

/-- 関数 g(x) = k(x + 1)。 -/
def g (k x : ℝ) : ℝ := k * (x + 1)

/-- 曲線 C: y = f(x)。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 直線 ℓ: y = g(x)。 -/
def ℓ (k : ℝ) : Set (ℝ × ℝ) := {p | p.2 = g k p.1}

open Topology

/-- f は偶関数：f(-x) = f(x)。 -/
theorem f_neg (x : ℝ) : f (-x) = f x := by
  rw [f, f, show (-x) ^ 3 - -x = -(x ^ 3 - x) by ring, abs_neg]

/-- x ≦ -1 または 0 ≦ x ≦ 1 のとき x³ - x ≦ 0 なので，f(x) = -x³ + x。 -/
theorem f_eq_neg_of_mem {x : ℝ} (hx : x ∈ Set.Iic (-1) ∪ Set.Icc 0 1) : f x = -x ^ 3 + x := by
  have : x ^ 3 - x ≤ 0 := by
    rcases hx with hx | hx
    · have hx : x ≤ -1 := hx
      nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ -1 - x by linarith)]
    · nlinarith [mul_nonneg (mul_nonneg hx.1 (show 0 ≤ 1 - x by linarith [hx.2]))
        (show 0 ≤ x + 1 by linarith [hx.1])]
  rw [f, abs_of_nonpos this]
  ring

/-- -1 ≦ x ≦ 0 または x ≧ 1 のとき x³ - x ≧ 0 なので，f(x) = x³ - x。 -/
theorem f_eq_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-1) 0 ∪ Set.Ici 1) : f x = x ^ 3 - x := by
  have : 0 ≤ x ^ 3 - x := by
    rcases hx with hx | hx
    · nlinarith [mul_nonneg
        (mul_nonneg (show 0 ≤ -x by linarith [hx.2]) (show 0 ≤ 1 - x by linarith [hx.2]))
        (show 0 ≤ x + 1 by linarith [hx.1])]
    · have hx : 1 ≤ x := hx
      nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 1 by linarith)]
  rw [f, abs_of_nonneg this]

/-- a = 1/√3 について，0 < a，3a² = 1，a < 1。 -/
theorem inv_sqrt_three_facts :
    0 < 1 / Real.sqrt 3 ∧ 3 * (1 / Real.sqrt 3) ^ 2 = 1 ∧ 1 / Real.sqrt 3 < 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := by positivity
  refine ⟨by positivity, by rw [div_pow, h3]; norm_num, ?_⟩
  rw [div_lt_one hpos]
  nlinarith

/-- f₀(x) = x³ - x の導関数は f₀'(x) = 3x² - 1。 -/
theorem hasDerivAt_cube_sub (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3 - x) (3 * x ^ 2 - 1) x := by
  convert (hasDerivAt_pow 3 x).sub (hasDerivAt_id' x) using 1

/-- f₀(x) = x³ - x は x ≦ -1/√3 で増加する（f₀'(x) > 0）。 -/
theorem strictMonoOn_cube_sub_Iic :
    StrictMonoOn (fun x : ℝ ↦ x ^ 3 - x) (Set.Iic (-(1 / Real.sqrt 3))) := by
  obtain ⟨ha, ha2, -⟩ := inv_sqrt_three_facts
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (by fun_prop)
  intro x hx
  rw [interior_Iic] at hx
  have hx : x < -(1 / Real.sqrt 3) := hx
  rw [(hasDerivAt_cube_sub x).deriv]
  nlinarith

/-- f₀(x) = x³ - x は -1/√3 ≦ x ≦ 1/√3 で減少する（f₀'(x) < 0）。 -/
theorem strictAntiOn_cube_sub_Icc :
    StrictAntiOn (fun x : ℝ ↦ x ^ 3 - x) (Set.Icc (-(1 / Real.sqrt 3)) (1 / Real.sqrt 3)) := by
  obtain ⟨ha, ha2, -⟩ := inv_sqrt_three_facts
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_cube_sub x).deriv]
  nlinarith [mul_pos (sub_pos.2 hx.1) (sub_pos.2 hx.2)]

/-- f₀(x) = x³ - x は x ≧ 1/√3 で増加する（f₀'(x) > 0）。 -/
theorem strictMonoOn_cube_sub_Ici :
    StrictMonoOn (fun x : ℝ ↦ x ^ 3 - x) (Set.Ici (1 / Real.sqrt 3)) := by
  obtain ⟨ha, ha2, -⟩ := inv_sqrt_three_facts
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop)
  intro x hx
  rw [interior_Ici] at hx
  have hx : 1 / Real.sqrt 3 < x := hx
  rw [(hasDerivAt_cube_sub x).deriv]
  nlinarith

/-- f = -f₀ なので，f は 0 ≦ x ≦ 1/√3 で増加する。 -/
theorem strictMonoOn_f_Icc_zero : StrictMonoOn f (Set.Icc 0 (1 / Real.sqrt 3)) := by
  obtain ⟨ha, -, ha1⟩ := inv_sqrt_three_facts
  refine ((strictAntiOn_cube_sub_Icc.mono ?_).neg).congr fun x hx ↦ ?_
  · exact Set.Icc_subset_Icc (by linarith) le_rfl
  · rw [f_eq_neg_of_mem (Or.inr ⟨hx.1, by linarith [hx.2]⟩)]
    ring

/-- f = -f₀ なので，f は 1/√3 ≦ x ≦ 1 で減少する。 -/
theorem strictAntiOn_f_Icc_one : StrictAntiOn f (Set.Icc (1 / Real.sqrt 3) 1) := by
  obtain ⟨ha, -, ha1⟩ := inv_sqrt_three_facts
  refine ((strictMonoOn_cube_sub_Ici.mono Set.Icc_subset_Ici_self).neg).congr fun x hx ↦ ?_
  rw [f_eq_neg_of_mem (Or.inr ⟨by linarith [hx.1], hx.2⟩)]
  ring

/-- f = f₀ なので，f は x ≧ 1 で増加する。 -/
theorem strictMonoOn_f_Ici_one : StrictMonoOn f (Set.Ici 1) := by
  obtain ⟨ha, -, ha1⟩ := inv_sqrt_three_facts
  refine (strictMonoOn_cube_sub_Ici.mono (Set.Ici_subset_Ici.2 ha1.le)).congr fun x hx ↦ ?_
  rw [f_eq_of_mem (Or.inr hx)]

/-- f(x) = 0 となるのは x = -1，0，1 のときで，f ≧ 0 だからそこで極小（最小）となる。 -/
theorem isLocalMin_f_of_eq_zero {x : ℝ} (hx : f x = 0) : IsLocalMin f x :=
  Filter.Eventually.of_forall fun y ↦ by rw [hx, f]; exact abs_nonneg _

/-- 0 < x < 1 または x > 1 のとき f(x) > 0。 -/
theorem f_pos_of_mem {x : ℝ} (hx : x ∈ Set.Ioo 0 1 ∪ Set.Ioi 1) : 0 < f x := by
  rcases hx with hx | hx
  · rw [f_eq_neg_of_mem (Or.inr (Set.Ioo_subset_Icc_self hx))]
    nlinarith [mul_pos hx.1 (sub_pos.2 hx.2), hx.1]
  · have hx : 1 < x := hx
    rw [f_eq_of_mem (Or.inr hx.le)]
    nlinarith [mul_pos (show 0 < x by linarith) (sub_pos.2 hx)]

/-- 増減表より，x ≧ 0 で f が極大となるのは x = 1/√3 のときだけ。 -/
theorem isLocalMax_f_iff_of_nonneg {x : ℝ} (hx : 0 ≤ x) : IsLocalMax f x ↔ x = 1 / Real.sqrt 3 := by
  obtain ⟨ha, -, ha1⟩ := inv_sqrt_three_facts
  constructor
  · intro hmax
    by_contra hne
    rcases hx.eq_or_lt with rfl | hx0
    · refine NyushiMath.not_isLocalMax_of_right ?_ hmax
      filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
      rw [show f 0 = 0 by simp [f]]
      exact f_pos_of_mem (Or.inl hy)
    rcases lt_trichotomy x (1 / Real.sqrt 3) with hxa | hxa | hxa
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn ⟨hx0.le, hxa⟩ strictMonoOn_f_Icc_zero hmax
    · exact hne hxa
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn ⟨hxa, hx1.le⟩ strictAntiOn_f_Icc_one hmax
    · refine NyushiMath.not_isLocalMax_of_right ?_ hmax
      filter_upwards [Ioo_mem_nhdsGT one_lt_two] with y hy
      rw [show f 1 = 0 by simp [f]]
      exact f_pos_of_mem (Or.inr hy.1)
    · exact NyushiMath.not_isLocalMax_of_strictMonoOn
        (show x ∈ Set.Ico 1 (x + 1) from ⟨hx1.le, by linarith⟩)
        (strictMonoOn_f_Ici_one.mono Set.Icc_subset_Ici_self) hmax
  · rintro rfl
    exact isLocalMax_of_mono_anti ha ha1
      (strictMonoOn_f_Icc_zero.monotoneOn.mono Set.Ioc_subset_Icc_self)
      (strictAntiOn_f_Icc_one.antitoneOn.mono Set.Ico_subset_Icc_self)

/-- 増減表より，x ≧ 0 で f が極小となるのは x = 0，1 のときだけ。 -/
theorem isLocalMin_f_iff_of_nonneg {x : ℝ} (hx : 0 ≤ x) : IsLocalMin f x ↔ x = 0 ∨ x = 1 := by
  obtain ⟨ha, -, ha1⟩ := inv_sqrt_three_facts
  constructor
  · intro hmin
    by_contra hne
    simp only [not_or] at hne
    have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm hne.1)
    rcases lt_or_ge x (1 / Real.sqrt 3) with hxa | hxa
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn ⟨hx0, hxa.le⟩ strictMonoOn_f_Icc_zero hmin
    rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨hxa, hx1⟩ strictAntiOn_f_Icc_one hmin
    · exact hne.2 hx1
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn
        (show x ∈ Set.Ioc 1 (x + 1) from ⟨hx1, by linarith⟩)
        (strictMonoOn_f_Ici_one.mono Set.Icc_subset_Ici_self) hmin
  · rintro (rfl | rfl) <;> exact isLocalMin_f_of_eq_zero (by simp [f])

/-- f は偶関数なので，f が x で極大となることと -x で極大となることは同値。 -/
theorem isLocalMax_f_neg_iff (x : ℝ) : IsLocalMax f (-x) ↔ IsLocalMax f x := by
  have hcomp : f ∘ Neg.neg = f := funext f_neg
  constructor
  · intro h
    simpa [hcomp] using h.comp_continuous continuous_neg.continuousAt
  · intro h
    rw [← neg_neg x] at h
    simpa [hcomp] using h.comp_continuous (g := Neg.neg) continuous_neg.continuousAt

/-- f は偶関数なので，f が x で極小となることと -x で極小となることは同値。 -/
theorem isLocalMin_f_neg_iff (x : ℝ) : IsLocalMin f (-x) ↔ IsLocalMin f x := by
  have hcomp : f ∘ Neg.neg = f := funext f_neg
  constructor
  · intro h
    simpa [hcomp] using h.comp_continuous continuous_neg.continuousAt
  · intro h
    rw [← neg_neg x] at h
    simpa [hcomp] using h.comp_continuous (g := Neg.neg) continuous_neg.continuousAt

/-- x ≧ 2 では f(x) = x³ - x ≧ x なので，x → ∞ で f(x) → ∞。 -/
theorem tendsto_f_atTop : Tendsto f atTop atTop := by
  refine Filter.tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [id, f_eq_of_mem (Or.inr (by change (1 : ℝ) ≤ x; linarith))]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ x by linarith) (show 0 ≤ x ^ 2 - 2 by nlinarith)]

/-- (1) C は y 軸対称で，点 (-1, 0)，(0, 0)，(1, 0) を通り，x < -1 および 0 < x < 1 では
y = -x³ + x，-1 < x < 0 および x > 1 では y = x³ - x のグラフに一致する。f が極大となるのは
x = ±1/√3 のときだけで，極小となるのは x = -1，0，1 のときだけであり，x → ±∞ で f(x) → ∞。 -/
theorem part1 :
    (∀ x, f (-x) = f x) ∧ f (-1) = 0 ∧ f 0 = 0 ∧ f 1 = 0 ∧
      (∀ x ∈ Set.Iio (-1) ∪ Set.Ioo 0 1, f x = -x ^ 3 + x) ∧
      (∀ x ∈ Set.Ioo (-1) 0 ∪ Set.Ioi 1, f x = x ^ 3 - x) ∧
      {x | IsLocalMax f x} = {-(1 / Real.sqrt 3), 1 / Real.sqrt 3} ∧
      {x | IsLocalMin f x} = {-1, 0, 1} ∧
      Tendsto f atTop atTop ∧ Tendsto f atBot atTop := by
  obtain ⟨ha, -, -⟩ := inv_sqrt_three_facts
  refine ⟨f_neg, by norm_num [f], by norm_num [f], by norm_num [f], fun x hx ↦ ?_, fun x hx ↦ ?_,
    ?_, ?_, tendsto_f_atTop, ?_⟩
  · rcases hx with hx | hx
    · exact f_eq_neg_of_mem (Or.inl (Set.Iio_subset_Iic_self hx))
    · exact f_eq_neg_of_mem (Or.inr (Set.Ioo_subset_Icc_self hx))
  · rcases hx with hx | hx
    · exact f_eq_of_mem (Or.inl (Set.Ioo_subset_Icc_self hx))
    · exact f_eq_of_mem (Or.inr (Set.Ioi_subset_Ici_self hx))
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases le_total 0 x with hx | hx
    · rw [isLocalMax_f_iff_of_nonneg hx]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · linarith
        · exact h
    · rw [← isLocalMax_f_neg_iff, isLocalMax_f_iff_of_nonneg (by linarith)]
      constructor
      · intro h; left; linarith
      · rintro (h | h)
        · linarith
        · linarith
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases le_total 0 x with hx | hx
    · rw [isLocalMin_f_iff_of_nonneg hx]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · linarith
        · exact Or.inl h
        · exact Or.inr h
    · rw [← isLocalMin_f_neg_iff, isLocalMin_f_iff_of_nonneg (by linarith)]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
      · rintro (h | h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
        · linarith
  · have hcomp : f ∘ Neg.neg = f := funext f_neg
    rw [← hcomp]
    exact tendsto_f_atTop.comp Filter.tendsto_neg_atBot_atTop

/-- 点 (x, y) が C と ℓ の共有点であるのは，y = g(x) かつ f(x) = g(x) のとき。よって共有点の個数は
方程式 f(x) = g(x) の実数解の個数に等しい。 -/
theorem encard_inter_eq (k : ℝ) : (C ∩ ℓ k).encard = {x | f x = g k x}.encard :=
  NyushiMath.encard_graph_inter_graph f (g k)

/-- x³ - x = (x + 1)(x² - x) と因数分解し，x + 1 の符号で場合分けすると，f(x) = g(x) は
x = -1，または x > -1 かつ |x² - x| = k，または x < -1 かつ x² - x = -k と同値。 -/
theorem f_eq_g_iff (k x : ℝ) :
    f x = g k x ↔ x = -1 ∨ (-1 < x ∧ |x ^ 2 - x| = k) ∨ (x < -1 ∧ x ^ 2 - x = -k) := by
  have hfx : f x = |x + 1| * |x ^ 2 - x| := by
    rw [f, ← abs_mul]
    ring_nf
  rw [hfx, g]
  rcases lt_trichotomy x (-1) with h | rfl | h
  · have h₁ : x + 1 < 0 := by linarith
    have h₂ : 0 ≤ x ^ 2 - x := by nlinarith
    rw [abs_of_neg h₁, abs_of_nonneg h₂]
    constructor
    · intro he
      have : (x + 1) * (x ^ 2 - x + k) = 0 := by linear_combination -he
      refine Or.inr (Or.inr ⟨h, ?_⟩)
      linarith [(mul_eq_zero.1 this).resolve_left h₁.ne]
    · rintro (h' | ⟨h', -⟩ | ⟨-, h'⟩)
      · linarith
      · linarith
      · rw [h']
        ring
  · simp
  · have h₁ : 0 < x + 1 := by linarith
    rw [abs_of_pos h₁, mul_comm k]
    constructor
    · intro he
      exact Or.inr (Or.inl ⟨h, mul_left_cancel₀ h₁.ne' he⟩)
    · rintro (h' | ⟨-, h'⟩ | ⟨h', -⟩)
      · linarith
      · rw [h']
      · linarith

/-- 2次方程式 x² - x = c の実数解の個数は，c + 1/4 > 0 なら2個，c + 1/4 = 0 なら1個（重解），
c + 1/4 < 0 なら0個（判別式）。 -/
theorem encard_sq_sub_eq (c : ℝ) :
    {x : ℝ | x ^ 2 - x = c}.encard =
      if 0 < c + 1 / 4 then 2 else if c + 1 / 4 = 0 then 1 else 0 := by
  have : {x : ℝ | x ^ 2 - x = c} = {x | x ^ 2 - 1 * x + -c = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  -- 判別式は 1 - 4(-c) = 4(c + 1/4)。
  rw [this, NyushiMath.encard_sq_sub_mul_add_eq_zero,
    show (1 : ℝ) ^ 2 - 4 * -c = 4 * (c + 1 / 4) by ring]
  simp

/-- 2次方程式 x² - x = c の実数解は高々2個。 -/
theorem encard_sq_sub_eq_le_two (c : ℝ) : {x : ℝ | x ^ 2 - x = c}.encard ≤ 2 := by
  rw [encard_sq_sub_eq]
  split_ifs <;> norm_num

/-- k ≦ 0 のとき，共有点の x 座標は -1 か x² - x = -k の解なので，共有点は高々3個。 -/
theorem encard_le_three_of_nonpos {k : ℝ} (hk : k ≤ 0) : {x | f x = g k x}.encard ≤ 3 := by
  have hsub : {x | f x = g k x} ⊆ {-1} ∪ {x : ℝ | x ^ 2 - x = -k} := by
    intro x hx
    rw [Set.mem_ofPred_eq, f_eq_g_iff] at hx
    rcases hx with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · have h0 : k = 0 := le_antisymm hk (h ▸ abs_nonneg _)
      subst h0
      exact Or.inr (by simpa using h)
    · exact Or.inr h
  calc {x | f x = g k x}.encard ≤ ({-1} ∪ {x : ℝ | x ^ 2 - x = -k}).encard :=
        Set.encard_le_encard hsub
    _ ≤ ({-1} : Set ℝ).encard + {x : ℝ | x ^ 2 - x = -k}.encard := Set.encard_union_le _ _
    _ ≤ 1 + 2 := by
        rw [Set.encard_singleton]
        exact add_le_add le_rfl (encard_sq_sub_eq_le_two _)
    _ = 3 := by norm_num

/-- k > 1/4 のとき，x² - x ≧ -1/4 > -k なので，共有点の x 座標は -1 か x² - x = k の解であり，
共有点は高々3個。 -/
theorem encard_le_three_of_quarter_lt {k : ℝ} (hk : 1 / 4 < k) : {x | f x = g k x}.encard ≤ 3 := by
  have hsub : {x | f x = g k x} ⊆ {-1} ∪ {x : ℝ | x ^ 2 - x = k} := by
    intro x hx
    rw [Set.mem_ofPred_eq, f_eq_g_iff] at hx
    have hq : -(1 / 4) ≤ x ^ 2 - x := by nlinarith [sq_nonneg (x - 1 / 2)]
    rcases hx with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · rcases (abs_eq (by linarith)).1 h with h' | h'
      · exact Or.inr h'
      · linarith
    · linarith
  calc {x | f x = g k x}.encard ≤ ({-1} ∪ {x : ℝ | x ^ 2 - x = k}).encard :=
        Set.encard_le_encard hsub
    _ ≤ ({-1} : Set ℝ).encard + {x : ℝ | x ^ 2 - x = k}.encard := Set.encard_union_le _ _
    _ ≤ 1 + 2 := by
        rw [Set.encard_singleton]
        exact add_le_add le_rfl (encard_sq_sub_eq_le_two _)
    _ = 3 := by norm_num

/-- 0 < k ≦ 1/4 のとき，共有点の x 座標は -1，x² - x = k の解（-1 < x），x² - x = -k の解
（0 < x < 1）であり，これらは互いに異なる。 -/
theorem encard_of_pos_of_le {k : ℝ} (hk : 0 < k) (hk' : k ≤ 1 / 4) :
    {x | f x = g k x}.encard =
      1 + ({x : ℝ | x ^ 2 - x = k}.encard + {x : ℝ | x ^ 2 - x = -k}.encard) := by
  have heq : {x | f x = g k x} = {-1} ∪ ({x : ℝ | x ^ 2 - x = k} ∪ {x : ℝ | x ^ 2 - x = -k}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, f_eq_g_iff]
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ((abs_eq hk.le).1 h)
      · nlinarith
    · rintro (h | h | h)
      · exact Or.inl h
      · refine Or.inr (Or.inl ⟨by nlinarith, by rw [h, abs_of_pos hk]⟩)
      · refine Or.inr (Or.inl ⟨by nlinarith, by rw [h, abs_neg, abs_of_pos hk]⟩)
  rw [heq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_singleton]
  · rw [Set.disjoint_left]
    intro x h₁ h₂
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    linarith
  · rw [Set.disjoint_singleton_left]
    rintro (h | h) <;> simp only [Set.mem_ofPred_eq] at h <;> norm_num at h <;> linarith

/-- 0 < k < 1/4 のとき，x² - x = k，x² - x = -k はともに異なる2つの実数解をもち，共有点は5個。 -/
theorem encard_of_pos_of_lt {k : ℝ} (hk : 0 < k) (hk' : k < 1 / 4) :
    {x | f x = g k x}.encard = 5 := by
  rw [encard_of_pos_of_le hk hk'.le, encard_sq_sub_eq, encard_sq_sub_eq]
  simp only [show (0 : ℝ) < k + 1 / 4 by linarith, show (0 : ℝ) < -k + 1 / 4 by linarith,
    ↓reduceIte]
  norm_num

/-- k = 1/4 のとき，x² - x = -1/4 は重解 x = 1/2 をもち（ℓ は C に x = 1/2 で接する），
共有点は4個。 -/
theorem encard_quarter : {x | f x = g (1 / 4) x}.encard = 4 := by
  rw [encard_of_pos_of_le (by norm_num) le_rfl, encard_sq_sub_eq, encard_sq_sub_eq]
  norm_num

/-- (2) C と ℓ がちょうど4つの共有点をもつのは k = 1/4 のときである。 -/
theorem part2 (k : ℝ) : (C ∩ ℓ k).encard = 4 ↔ k = 1 / 4 := by
  rw [encard_inter_eq]
  constructor
  · intro h
    by_contra hk
    rcases le_or_gt k 0 with h0 | h0
    · have := encard_le_three_of_nonpos h0
      rw [h] at this
      norm_num at this
    rcases lt_trichotomy k (1 / 4) with h1 | h1 | h1
    · rw [encard_of_pos_of_lt h0 h1] at h
      norm_num at h
    · exact hk h1
    · have := encard_le_three_of_quarter_lt h1
      rw [h] at this
      norm_num at this
  · rintro rfl
    exact encard_quarter


namespace Alt.Tangent

/-- 0 < t < 1 では f(x) = -x³ + x なので，f'(t) = -3t² + 1。 -/
theorem hasDerivAt_f_of_mem {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : HasDerivAt f (-3 * t ^ 2 + 1) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ -x ^ 3 + x) (-3 * t ^ 2 + 1) t := by
    convert ((hasDerivAt_pow 3 t).neg).add (hasDerivAt_id' t) using 1
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact f_eq_neg_of_mem (Or.inr (Set.Ioo_subset_Icc_self hx))

/-- 0 < t < 1 での C の接線 y = (-3t² + 1)(x - t) - t³ + t が点 (-1, 0) を通る条件は
2t³ + 3t² - 1 = (t + 1)²(2t - 1) = 0，すなわち t = 1/2 で，このとき傾きは k = 1/4。 -/
theorem exists_tangent_iff (k : ℝ) :
    (∃ t ∈ Set.Ioo 0 1, f t = g k t ∧ HasDerivAt f k t) ↔ k = 1 / 4 := by
  constructor
  · rintro ⟨t, ht, hft, hd⟩
    have hk : k = -3 * t ^ 2 + 1 := hd.unique (hasDerivAt_f_of_mem ht)
    rw [f_eq_neg_of_mem (Or.inr (Set.Ioo_subset_Icc_self ht)), g, hk] at hft
    have h : (t + 1) ^ 2 * (2 * t - 1) = 0 := by linear_combination hft
    have ht' : 2 * t - 1 = 0 :=
      (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 (by linarith [ht.1]))
    rw [hk]
    nlinarith
  · rintro rfl
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · rw [f_eq_neg_of_mem (Or.inr ⟨by norm_num, by norm_num⟩), g]
      norm_num
    · convert hasDerivAt_f_of_mem (show (1 / 2 : ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num, by norm_num⟩)
        using 1
      norm_num

/-- 接線の傾きが k のとき，0 < x < 1 で f(x) - g(x) = -(x - t)²(x + 2t) となるので，
ℓ が x = t（0 < t < 1）で C に接するなら，0 < x < 1 の共有点は接点だけ。 -/
theorem eq_of_tangent {k t x : ℝ} (ht : t ∈ Set.Ioo 0 1) (hft : f t = g k t)
    (hd : HasDerivAt f k t) (hx : x ∈ Set.Ioo 0 1) (hfx : f x = g k x) : x = t := by
  have hk : k = -3 * t ^ 2 + 1 := hd.unique (hasDerivAt_f_of_mem ht)
  rw [f_eq_neg_of_mem (Or.inr (Set.Ioo_subset_Icc_self ht)), g] at hft
  rw [f_eq_neg_of_mem (Or.inr (Set.Ioo_subset_Icc_self hx)), g] at hfx
  have h : (x - t) ^ 2 * (x + 2 * t) = 0 := by
    linear_combination hft - hfx - (x - t) * hk
  have := (mul_eq_zero.1 h).resolve_right (by linarith [hx.1, ht.1])
  linarith [pow_eq_zero_iff two_ne_zero |>.1 this]

/-- k > 0 で，0 < x < 1 の共有点が x = t だけなら，ℓ は x = t で C に接する：x = 0，1 では
f(x) < g(x) なので，0 < u < 1 で f(u) > g(u) となる u があれば，中間値の定理より 0 < x < u と
u < x < 1 に1つずつ共有点ができる。よって 0 < x < 1 で f(x) - g(x) ≦ 0 であり，f(x) - g(x) は
x = t で極大値 0 をとるので，f'(t) - k = 0。 -/
theorem hasDerivAt_of_unique {k t : ℝ} (hk : 0 < k) (ht : t ∈ Set.Ioo 0 1) (hft : f t = g k t)
    (huniq : ∀ x ∈ Set.Ioo 0 1, f x = g k x → x = t) : HasDerivAt f k t := by
  have hcont : Continuous fun x ↦ f x - g k x := by
    unfold f g
    fun_prop
  have h0 : f 0 - g k 0 < 0 := by
    simp only [f, g]
    norm_num
    exact hk
  have h1 : f 1 - g k 1 < 0 := by
    simp only [f, g]
    norm_num
    exact hk
  have hle : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f u - g k u ≤ 0 := by
    intro u hu
    by_contra! hpos
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo hu.1.le hcont.continuousOn ⟨h0, hpos⟩
    obtain ⟨y, hy, hy'⟩ := intermediate_value_Ioo' hu.2.le hcont.continuousOn ⟨h1, hpos⟩
    have hxt := huniq x ⟨hx.1, hx.2.trans hu.2⟩ (sub_eq_zero.1 hx')
    have hyt := huniq y ⟨hu.1.trans hy.1, hy.2⟩ (sub_eq_zero.1 hy')
    linarith [hx.2, hy.1]
  have hmax : IsLocalMax (fun x ↦ f x - g k x) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [sub_eq_zero.2 hft]
    exact hle x hx
  have hg : HasDerivAt (g k) k t := by
    have h := ((hasDerivAt_id' t).add_const 1).const_mul k
    rw [mul_one] at h
    exact h
  have hd := hasDerivAt_f_of_mem ht
  have := hmax.hasDerivAt_eq_zero (hd.sub hg)
  rwa [sub_eq_zero.1 this] at hd

/-- k > 0 のとき，0 < x < 1 の共有点がただ1つであるのは，ℓ が 0 < x < 1 の範囲で C に接するとき。 -/
theorem encard_Ioo_eq_one_iff_tangent {k : ℝ} (hk : 0 < k) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | f x = g k x}.encard = 1 ↔
      ∃ t ∈ Set.Ioo 0 1, f t = g k t ∧ HasDerivAt f k t := by
  rw [Set.encard_eq_one]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨ht, hft⟩ : t ∈ {x ∈ Set.Ioo (0 : ℝ) 1 | f x = g k x} := h ▸ Set.mem_singleton t
    exact ⟨t, ht, hft, hasDerivAt_of_unique hk ht hft fun x hx hfx ↦
      Set.mem_singleton_iff.1 (h ▸ ⟨hx, hfx⟩)⟩
  · rintro ⟨t, ht, hft, hd⟩
    exact ⟨t, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨ht, hft⟩, fun x hx ↦ eq_of_tangent ht hft hd hx.1 hx.2⟩⟩

/-- k > 0 のとき，共有点の x 座標は -1，-1 < x の範囲の x² - x = k の解，0 < x < 1 の共有点に
分かれる。 -/
theorem encard_eq_add_of_pos {k : ℝ} (hk : 0 < k) :
    {x | f x = g k x}.encard =
      1 + ({x : ℝ | -1 < x ∧ x ^ 2 - x = k}.encard +
        {x ∈ Set.Ioo (0 : ℝ) 1 | f x = g k x}.encard) := by
  have heq : {x | f x = g k x} =
      {-1} ∪ ({x : ℝ | -1 < x ∧ x ^ 2 - x = k} ∪ {x ∈ Set.Ioo (0 : ℝ) 1 | f x = g k x}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases (f_eq_g_iff k x).1 hx with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl h
      · rcases (abs_eq hk.le).1 h' with h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · -- x² - x = -k < 0 より 0 < x < 1
          exact Or.inr (Or.inr ⟨⟨by nlinarith, by nlinarith⟩, hx⟩)
      · nlinarith
    · rintro (h | ⟨h, h'⟩ | ⟨-, h⟩)
      · exact (f_eq_g_iff k x).2 (Or.inl h)
      · exact (f_eq_g_iff k x).2 (Or.inr (Or.inl ⟨h, by rw [h', abs_of_pos hk]⟩))
      · exact h
  rw [heq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_singleton]
  · rw [Set.disjoint_left]
    rintro x ⟨-, h₁⟩ ⟨⟨h₂, h₃⟩, -⟩
    nlinarith [mul_pos h₂ (sub_pos.2 h₃)]
  · rw [Set.disjoint_singleton_left]
    rintro (⟨h, -⟩ | ⟨⟨h, -⟩, -⟩) <;> norm_num at h

/-- k > 0 で，0 < x < 1 に共有点 x があるなら，k = x(1 - x) < 2 なので，x² - x = k の2解は
ともに -1 より大きい。 -/
theorem encard_eq_two_of_mem {k x : ℝ} (hk : 0 < k) (hx : x ∈ Set.Ioo 0 1) (hfx : f x = g k x) :
    {x : ℝ | -1 < x ∧ x ^ 2 - x = k}.encard = 2 := by
  have hk2 : k < 2 := by
    rw [f_eq_neg_of_mem (Or.inr (Set.Ioo_subset_Icc_self hx)), g] at hfx
    have : k = x * (1 - x) :=
      mul_right_cancel₀ (show x + 1 ≠ 0 by linarith [hx.1]) (by linear_combination -hfx)
    nlinarith [hx.1, hx.2]
  have heq : {x : ℝ | -1 < x ∧ x ^ 2 - x = k} = {x : ℝ | x ^ 2 - x = k} := by
    ext y
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hy
    nlinarith
  rw [heq, encard_sq_sub_eq, ite_eq_left (by linarith)]

/-- k > 0 のとき，C と ℓ の共有点がちょうど4つであるのは，0 < x < 1 の共有点がただ1つのとき。
0 < x < 1 に共有点がなければ共有点は高々3個で，あれば，ほかの共有点は x = -1 と x² - x = k の
2解の3個。 -/
theorem encard_eq_four_iff_of_pos {k : ℝ} (hk : 0 < k) :
    {x | f x = g k x}.encard = 4 ↔ {x ∈ Set.Ioo (0 : ℝ) 1 | f x = g k x}.encard = 1 := by
  rw [encard_eq_add_of_pos hk]
  rcases Set.eq_empty_or_nonempty {x ∈ Set.Ioo (0 : ℝ) 1 | f x = g k x} with h | ⟨x, hx, hfx⟩
  · have h₂ : {x : ℝ | -1 < x ∧ x ^ 2 - x = k}.encard ≤ 2 :=
      (Set.encard_le_encard (Set.sep_subset_ofPred (Set.Ioi (-1)) _)).trans
        (encard_sq_sub_eq_le_two k)
    rw [h, Set.encard_empty, add_zero]
    refine iff_of_false (fun h₄ ↦ ?_) (by norm_num)
    have := h₄ ▸ add_le_add_right h₂ 1
    norm_num at this
  · rw [encard_eq_two_of_mem hk hx hfx, ← add_assoc, show (1 + 2 : ℕ∞) = 3 by norm_num,
      show (4 : ℕ∞) = 3 + 1 by norm_num]
    exact (ENat.add_right_injective_of_ne_top (n := 3) (by norm_num)).eq_iff

/-- 点 (-1, 0) はつねに共有点で，C と ℓ がちょうど4つの共有点をもつのは，ℓ が 0 < x < 1 の範囲で
C に接するとき（-1 < x < 0，0 < x < 1，x > 1 にそれぞれ1つずつ共有点をもつとき）である。 -/
theorem encard_eq_four_iff_tangent (k : ℝ) :
    (C ∩ ℓ k).encard = 4 ↔ ∃ t ∈ Set.Ioo 0 1, f t = g k t ∧ HasDerivAt f k t := by
  rw [encard_inter_eq]
  rcases le_or_gt k 0 with hk | hk
  · -- k ≦ 0 のとき共有点は高々3個で，0 < x < 1 では f(x) > 0 ≧ g(x) なので接することもない
    refine iff_of_false (fun h ↦ ?_) ?_
    · have h₃ := encard_le_three_of_nonpos hk
      rw [h] at h₃
      norm_num at h₃
    · rintro ⟨t, ht, hft, -⟩
      have := f_pos_of_mem (Or.inl ht)
      rw [hft, g] at this
      nlinarith [ht.1]
  · rw [encard_eq_four_iff_of_pos hk, encard_Ioo_eq_one_iff_tangent hk]

/-- (2) 別解（接線）：C と ℓ がちょうど4つの共有点をもつのは k = 1/4 のときである。 -/
theorem part2 (k : ℝ) : (C ∩ ℓ k).encard = 4 ↔ k = 1 / 4 :=
  (encard_eq_four_iff_tangent k).trans (exists_tangent_iff k)

end Alt.Tangent

end NyushiMath.Kobe.Y2025.Science.Problem01
