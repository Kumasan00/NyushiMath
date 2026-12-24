module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Integral
import NyushiMath.Lib.IntermediateValue
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RegionBetween

/-!
# 慶應義塾大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Medicine/Problem04/README.md)

関数 f(x) の定義域は x > 1 なので，曲線・接点・極値をとる x・方程式の解は，条件 1 < x を付けて表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Medicine.Problem04

open MeasureTheory Filter Topology Real Polynomial

/-- 関数 f(x) = 1/(x - 1) - a/x²（定義域は x > 1）。 -/
noncomputable def f (a x : ℝ) : ℝ := 1 / (x - 1) - a / x ^ 2

/-- 曲線 y = f(x)（x > 1）。 -/
def curve (a : ℝ) : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ p.2 = f a p.1}

/-- 直線 y = c（c = 0 のときは x 軸）。 -/
def line (c : ℝ) : Set (ℝ × ℝ) := {p | p.2 = c}

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (a t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = deriv (f a) t * (p.1 - t) + f a t}

/-- (1) の対象：曲線 y = f(x) が x 座標 t（t > 1）の点で x 軸と接する（x 軸がその点における接線で
ある）。 -/
def IsTangentAt (a t : ℝ) : Prop := 1 < t ∧ tangent a t = line 0

/-- 曲線 y = f(x) と直線 y = c で囲まれた部分：曲線上にも直線上にもない点のうち，曲線と直線を
横切らずに行ける範囲（曲線と直線の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def region (a c : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve a ∪ line c ∧
    Bornology.IsBounded (connectedComponentIn (curve a ∪ line c)ᶜ p)}

/-- 曲線 y = f(x) と直線 y = c で囲まれた部分の面積。 -/
noncomputable def area (a c : ℝ) : ℝ := (volume (region a c)).toReal

/-- (4) の g の条件：a > α のとき，f(x) は x = g(a) で極大値をとる（α に (さ) の値 27/8 を代入）。 -/
def IsG (g : ℝ → ℝ) : Prop := ∀ a, 27 / 8 < a → 1 < g a ∧ IsLocalMax (f a) (g a)

/-- (4) の h の条件：a > α のとき，h(a) は方程式 f(x) = f(g(a)) の x = g(a) 以外の解である
（α に (さ) の値 27/8 を代入）。 -/
def IsH (g h : ℝ → ℝ) : Prop :=
  ∀ a, 27 / 8 < a → 1 < h a ∧ h a ≠ g a ∧ f a (h a) = f a (g a)

/-- 導関数：x > 1 で f'(x) = -1/(x - 1)² + 2a/x³。 -/
theorem hasDerivAt_f (a : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (f a) (-1 / (x - 1) ^ 2 + 2 * a / x ^ 3) x := by
  have h₁ : x - 1 ≠ 0 := by linarith
  have h₀ : x ≠ 0 := by linarith
  convert! (((hasDerivAt_id x).sub_const 1).fun_inv h₁).sub
    ((hasDerivAt_const x a).fun_div (hasDerivAt_pow 2 x) (pow_ne_zero 2 h₀)) using 1
  · ext y
    simp [f]
  · simp only [id_eq]
    field_simp
    ring

/-- f は x > 1 で連続。 -/
theorem continuousOn_f (a : ℝ) : ContinuousOn (f a) (Set.Ioi 1) :=
  fun _ hx ↦ (hasDerivAt_f a hx).continuousAt.continuousWithinAt

/-- 停留点の条件 f'(x) = 0 を a について解いた関数 A(x) = x³/(2(x - 1)²)。 -/
noncomputable def A (x : ℝ) : ℝ := x ^ 3 / (2 * (x - 1) ^ 2)

/-- x > 1 で f'(x) = (2/x³)(a - A(x))。f'(x) の符号は a - A(x) の符号と同じ。 -/
theorem deriv_f (a : ℝ) {x : ℝ} (hx : 1 < x) : deriv (f a) x = 2 / x ^ 3 * (a - A x) := by
  have h₁ : x - 1 ≠ 0 := by linarith
  have h₀ : x ≠ 0 := by linarith
  rw [(hasDerivAt_f a hx).deriv, A]
  field_simp
  ring

/-- x > 1 で A'(x) = x²(x - 3)/(2(x - 1)³)。 -/
theorem hasDerivAt_A {x : ℝ} (hx : 1 < x) :
    HasDerivAt A (x ^ 2 * (x - 3) / (2 * (x - 1) ^ 3)) x := by
  have h₁ : x - 1 ≠ 0 := by linarith
  convert! (hasDerivAt_pow 3 x).fun_div
    ((((hasDerivAt_id x).sub_const 1).fun_pow 2).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 h₁)) using 1
  simp only [id_eq]
  field_simp
  ring

/-- A は x > 1 で連続。 -/
theorem continuousOn_A : ContinuousOn A (Set.Ioi 1) :=
  fun _ hx ↦ (hasDerivAt_A hx).continuousAt.continuousWithinAt

/-- A は 1 < x ≤ 3 で減少する。 -/
theorem strictAntiOn_A : StrictAntiOn A (Set.Ioc 1 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 1 3) (continuousOn_A.mono fun x hx ↦ hx.1) ?_
  intro x hx
  rw [interior_Ioc] at hx
  have h₁ : 0 < x - 1 := by linarith [hx.1]
  rw [(hasDerivAt_A hx.1).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos (by linarith) 2) (by linarith [hx.2])) (by positivity)

/-- A は x ≥ 3 で増加する。 -/
theorem strictMonoOn_A : StrictMonoOn A (Set.Ici 3) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 3)
    (continuousOn_A.mono fun x (hx : 3 ≤ x) ↦ (by linarith : (1 : ℝ) < x)) ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  have h₁ : 0 < x - 1 := by linarith
  have h₃ : 0 < x - 3 := by linarith
  rw [(hasDerivAt_A (by linarith)).deriv]
  positivity

/-- A の最小値は A(3) = 27/8。 -/
theorem A_three : A 3 = 27 / 8 := by norm_num [A]

/-- x > 1，x ≠ 3 で A(x) > 27/8。 -/
theorem lt_A {x : ℝ} (hx : 1 < x) (hx3 : x ≠ 3) : 27 / 8 < A x := by
  rw [← A_three]
  rcases lt_or_gt_of_ne hx3 with h | h
  · exact strictAntiOn_A ⟨hx, h.le⟩ ⟨by norm_num, le_rfl⟩ h
  · exact strictMonoOn_A le_rfl h.le h

/-- a > 27/8 のとき，x > 1 で A(x) = a となる x が，3 の両側にある。 -/
theorem exists_A_eq {a : ℝ} (ha : 27 / 8 < a) :
    ∃ s u, 1 < s ∧ s < 3 ∧ 3 < u ∧ A s = a ∧ A u = a := by
  -- x → 1 + 0，x → ∞ で A(x) → ∞ であること：A(1 + 1/(2a)) > a，A(2a) > a
  have hl : a < A (1 + 1 / (2 * a)) := by
    have : A (1 + 1 / (2 * a)) = 2 * a ^ 2 * (1 + 1 / (2 * a)) ^ 3 := by
      rw [A]
      field_simp
      ring
    have h1 : 1 ≤ (1 + 1 / (2 * a)) ^ 3 := one_le_pow₀ (by
      have : 0 < 1 / (2 * a) := by positivity
      linarith)
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * a ^ 2)]
  have hr : a < A (2 * a) := by
    have h₁ : 0 < 2 * a - 1 := by linarith
    rw [A, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos (by linarith : 0 < a) (by linarith : 0 < 4 * a - 1)]
  have hlt : 1 / (2 * a) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hpos : 0 < 1 / (2 * a) := by positivity
  obtain ⟨s, u, hs, hu, h⟩ := NyushiMath.eq_pair_of_strictAntiOn_of_strictMonoOn
    (D := Set.Ioi 1) Set.ordConnected_Ioi (b := 3) (k := a) strictAntiOn_A
    (strictMonoOn_A.mono fun x hx ↦ hx.2) continuousOn_A (by norm_num)
    (by rwa [A_three]) (u := 1 + 1 / (2 * a)) (v := 2 * a) (by simpa using by linarith)
    (by linarith) hl
    (by simp only [Set.mem_Ioi]; linarith) (by linarith) hr
  have hs' : s ∈ {x ∈ Set.Ioi 1 | A x = a} := h ▸ Set.mem_insert _ _
  have hu' : u ∈ {x ∈ Set.Ioi 1 | A x = a} := h ▸ Set.mem_insert_of_mem _ rfl
  exact ⟨s, u, hs'.1, hs, hu, hs'.2, hu'.2⟩

/-- 増減表（a > 27/8）：A(s) = A(u) = a，1 < s < 3 < u のとき，f は 1 < x ≤ s で減少，s ≤ x ≤ u で
増加，x ≥ u で減少する。 -/
theorem monotone_f {a s u : ℝ} (hs : 1 < s) (hs3 : s < 3) (hu : 3 < u) (hAs : A s = a)
    (hAu : A u = a) :
    StrictAntiOn (f a) (Set.Ioc 1 s) ∧ StrictMonoOn (f a) (Set.Icc s u) ∧
      StrictAntiOn (f a) (Set.Ici u) := by
  have hc {x : ℝ} (hx : 1 < x) : 0 < 2 / x ^ 3 := by
    have : 0 < x := by linarith
    positivity
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ioc 1 s) ((continuousOn_f a).mono fun x hx ↦ hx.1) ?_,
    strictMonoOn_of_deriv_pos (convex_Icc s u)
      ((continuousOn_f a).mono fun x hx ↦ hs.trans_le hx.1) ?_,
    strictAntiOn_of_deriv_neg (convex_Ici u)
      ((continuousOn_f a).mono fun x (hx : u ≤ x) ↦ (by linarith : (1 : ℝ) < x)) ?_⟩
  · intro x hx
    rw [interior_Ioc] at hx
    rw [deriv_f a hx.1]
    have := strictAntiOn_A ⟨hx.1, by linarith [hx.2]⟩ ⟨hs, hs3.le⟩ hx.2
    exact mul_neg_of_pos_of_neg (hc hx.1) (by linarith)
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 := hs.trans hx.1
    rw [deriv_f a hx1]
    refine mul_pos (hc hx1) ?_
    rcases le_total x 3 with h | h
    · linarith [strictAntiOn_A ⟨hs, hs3.le⟩ ⟨hx1, h⟩ hx.1]
    · linarith [strictMonoOn_A h hu.le hx.2]
  · intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [deriv_f a (by linarith)]
    have := strictMonoOn_A hu.le (hu.trans hx).le hx
    exact mul_neg_of_pos_of_neg (hc (by linarith)) (by linarith)

/-- 極値をとる x では f'(x) = 0，すなわち A(x) = a。 -/
theorem A_eq_of_isLocalExtr {a x : ℝ} (hx : 1 < x) (h : IsLocalExtr (f a) x) : A x = a := by
  have h0 := h.deriv_eq_zero
  rw [deriv_f a hx] at h0
  have : 2 / x ^ 3 ≠ 0 := by
    have : 0 < x := by linarith
    positivity
  linarith [(mul_eq_zero.1 h0).resolve_left this]

/-- a > 27/8 のとき，f(x) が極大値をとるのは，A(x) = a の解のうち 3 より大きいほう。 -/
theorem isLocalMax_iff {a x : ℝ} (ha : 27 / 8 < a) :
    1 < x ∧ IsLocalMax (f a) x ↔ 3 < x ∧ A x = a := by
  obtain ⟨s, u, hs, hs3, hu, hAs, hAu⟩ := exists_A_eq ha
  obtain ⟨-, hf₂, hf₃⟩ := monotone_f hs hs3 hu hAs hAu
  constructor
  · rintro ⟨hx, h⟩
    have hA := A_eq_of_isLocalExtr hx (Or.inr h)
    refine ⟨?_, hA⟩
    by_contra! hx3
    -- 3 以下の解は x = s で，その右側で f は増加するから，極大でない
    obtain rfl : x = s := strictAntiOn_A.injOn ⟨hx, hx3⟩ ⟨hs, hs3.le⟩ (hA.trans hAs.symm)
    exact NyushiMath.not_isLocalMax_of_strictMonoOn ⟨le_rfl, hs3.trans hu⟩ hf₂ h
  · rintro ⟨hx, hA⟩
    obtain rfl : x = u := strictMonoOn_A.injOn hx.le hu.le (hA.trans hAu.symm)
    refine ⟨by linarith, ?_⟩
    filter_upwards [Ioi_mem_nhds (hs3.trans hu)] with y hy
    rcases le_total y x with h | h
    · exact hf₂.monotoneOn ⟨(Set.mem_Ioi.1 hy).le, h⟩ ⟨(hs3.trans hu).le, le_rfl⟩ h
    · exact hf₃.antitoneOn le_rfl h h

/-- a > 27/8 のとき，f(x) が極大値をとる x はただ1つ存在する。 -/
theorem existsUnique_isLocalMax {a : ℝ} (ha : 27 / 8 < a) :
    ∃! x, 1 < x ∧ IsLocalMax (f a) x := by
  obtain ⟨-, u, -, -, hu, -, hAu⟩ := exists_A_eq ha
  refine ⟨u, (isLocalMax_iff ha).2 ⟨hu, hAu⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy, hAy⟩ := (isLocalMax_iff ha).1 hy
  exact strictMonoOn_A.injOn hy.le hu.le (hAy.trans hAu.symm)

/-- A(u) = a（u > 3）のとき，極大値は f(u) = (u - 2)/(2(u - 1)²)。 -/
theorem f_eq {a u : ℝ} (hu : 3 < u) (hA : A u = a) : f a u = (u - 2) / (2 * (u - 1) ^ 2) := by
  have h₁ : u - 1 ≠ 0 := by linarith
  have h₀ : u ≠ 0 := by linarith
  rw [← hA, f, A]
  field_simp
  ring

/-- A(u) = a（u > 3）のとき，極大値 f(u) は正。 -/
theorem f_pos {a u : ℝ} (hu : 3 < u) (hA : A u = a) : 0 < f a u := by
  rw [f_eq hu hA]
  have h₁ : 0 < u - 1 := by linarith
  exact div_pos (by linarith) (by positivity)

/-- A(u) = a（u > 3）のとき，c = f(u) とおくと，c - f(x) の分子の3次式は u を重解にもち，残りの解は
u/(u - 2)：c - f(x) = c(x - u)²(x - u/(u - 2))/(x²(x - 1))。 -/
theorem sub_f_eq {a u x : ℝ} (hu : 3 < u) (hA : A u = a) (hx : 1 < x) :
    f a u - f a x = f a u * ((x - u / (u - 2)) * (x - u) ^ 2) / (x ^ 2 * (x - 1)) := by
  have h₁ : u - 1 ≠ 0 := by linarith
  have h₂ : u - 2 ≠ 0 := by linarith
  have hx₁ : x - 1 ≠ 0 := by linarith
  have hx₀ : x ≠ 0 := by linarith
  rw [f_eq hu hA, f, ← hA, A]
  field_simp
  ring

/-- u > 3 のとき 1 < u/(u - 2) < 3。 -/
theorem other_mem {u : ℝ} (hu : 3 < u) : 1 < u / (u - 2) ∧ u / (u - 2) < 3 := by
  have h₂ : 0 < u - 2 := by linarith
  rw [lt_div_iff₀ h₂, div_lt_iff₀ h₂]
  constructor <;> linarith

/-- A(u) = a（u > 3）のとき，方程式 f(x) = f(u) の解は x = u，u/(u - 2)。 -/
theorem f_eq_f_iff {a u x : ℝ} (hu : 3 < u) (hA : A u = a) (hx : 1 < x) :
    f a x = f a u ↔ x = u ∨ x = u / (u - 2) := by
  have hx₁ : 0 < x - 1 := by linarith
  have hx₀ : 0 < x := by linarith
  rw [eq_comm, ← sub_eq_zero, sub_f_eq hu hA hx, div_eq_zero_iff,
    or_iff_left (by positivity), mul_eq_zero, or_iff_right (f_pos hu hA).ne', mul_eq_zero,
    pow_eq_zero_iff two_ne_zero, sub_eq_zero, sub_eq_zero, or_comm]

/-- a > 27/8 で，f(x) が x = u で極大値をとるとき，方程式 f(x) = f(u) の x = u 以外の解は
ただ1つ存在する。 -/
theorem existsUnique_other {a u : ℝ} (ha : 27 / 8 < a) (hu : 1 < u) (hmax : IsLocalMax (f a) u) :
    ∃! x, 1 < x ∧ x ≠ u ∧ f a x = f a u := by
  obtain ⟨hu, hA⟩ := (isLocalMax_iff ha).1 ⟨hu, hmax⟩
  obtain ⟨h1, h3⟩ := other_mem hu
  refine ⟨u / (u - 2), ⟨h1, by linarith, (f_eq_f_iff hu hA h1).2 (Or.inr rfl)⟩, ?_⟩
  rintro y ⟨hy, hyu, h⟩
  exact ((f_eq_f_iff hu hA hy).1 h).resolve_left hyu

/-- (4) の条件を満たす関数 g，h が存在する。 -/
theorem exists_isG_isH : ∃ g h, IsG g ∧ IsH g h := by
  choose! g hg using fun a (ha : 27 / 8 < a) ↦ (existsUnique_isLocalMax ha).exists
  choose! h hh using fun a (ha : 27 / 8 < a) ↦
    (existsUnique_other ha (hg a ha).1 (hg a ha).2).exists
  exact ⟨g, h, hg, hh⟩

/-- x 軸が x = t における接線であることは，f(t) = 0 かつ f'(t) = 0 と同値。 -/
theorem tangent_eq_line_zero_iff (a t : ℝ) :
    tangent a t = line 0 ↔ f a t = 0 ∧ deriv (f a) t = 0 := by
  constructor
  · intro h
    have h₁ : (t, f a t) ∈ line 0 := by
      rw [← h]
      simp [tangent]
    have h₂ : (t + 1, deriv (f a) t + f a t) ∈ line 0 := by
      rw [← h]
      simp [tangent]
    simp only [line, Set.mem_ofPred_eq] at h₁ h₂
    exact ⟨h₁, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    simp [tangent, line, h₁, h₂]

/-- (1) (あ)(い) 曲線 y = f(x) が x 軸と接するのは a = 4 のときで，その接点の x 座標は 2 である。 -/
theorem part1 {a : ℝ} (ha : 0 < a) (t : ℝ) : IsTangentAt a t ↔ a = 4 ∧ t = 2 := by
  rw [IsTangentAt, tangent_eq_line_zero_iff]
  constructor
  · rintro ⟨ht, h₀, h₁⟩
    have ht₁ : 0 < t - 1 := by linarith
    have ht₀ : 0 < t := by linarith
    -- f(t) = 0 から t² = a(t - 1)，f'(t) = 0 から t³ = 2a(t - 1)²
    have e₀ : t ^ 2 = a * (t - 1) := by
      rw [f, sub_eq_zero, div_eq_div_iff ht₁.ne' (by positivity)] at h₀
      linarith
    have e₁ : t ^ 3 = 2 * a * (t - 1) ^ 2 := by
      rw [(hasDerivAt_f a ht).deriv] at h₁
      field_simp at h₁
      linarith
    -- t³ = 2(t - 1)·a(t - 1) = 2(t - 1)t² から t = 2(t - 1)
    have e₂ : t ^ 2 * (t - 2) = 0 := by linear_combination 2 * (t - 1) * e₀ - e₁
    have ht2 : t = 2 := by
      linarith [(mul_eq_zero.1 e₂).resolve_left (by positivity)]
    subst ht2
    exact ⟨by linarith, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, by norm_num [f], ?_⟩
    rw [(hasDerivAt_f 4 (by norm_num)).deriv]
    norm_num

/-- 曲線 y = f(x) と直線 y = f(u)（u は極大値をとる x）で囲まれた部分は，u/(u - 2) ≤ x ≤ u の範囲で
曲線と直線に挟まれた部分で，その面積は ∫ (f(u) - f(x)) dx。 -/
theorem area_eq_integral {a u : ℝ} (hu : 3 < u) (hA : A u = a) :
    area a (f a u) = ∫ x in u / (u - 2)..u, (f a u - f a x) := by
  have ha : 27 / 8 < a := hA ▸ lt_A (by linarith) hu.ne'
  obtain ⟨s, u', hs, hs3, hu', hAs, hAu'⟩ := exists_A_eq ha
  obtain rfl : u = u' := strictMonoOn_A.injOn hu.le hu'.le (hA.trans hAu'.symm)
  obtain ⟨hf₁, hf₂, hf₃⟩ := monotone_f hs hs3 hu hAs hA
  obtain ⟨hw1, hw3⟩ := other_mem hu
  have hc := f_pos hu hA
  -- 曲線と直線の上下
  have hsub {x : ℝ} (hx : 1 < x) : f a u - f a x =
      f a u * ((x - u / (u - 2)) * (x - u) ^ 2) / (x ^ 2 * (x - 1)) := sub_f_eq hu hA hx
  have hle {x : ℝ} (hx : u / (u - 2) ≤ x) : f a x ≤ f a u := by
    have h₁ : 0 < x - 1 := by linarith
    have h₂ : 0 ≤ x - u / (u - 2) := by linarith
    rw [← sub_nonneg, hsub (by linarith)]
    positivity
  have hge {x : ℝ} (hx1 : 1 < x) (hx : x ≤ u / (u - 2)) : f a u ≤ f a x := by
    have h₁ : 0 < x - 1 := by linarith
    have h₂ : x - u / (u - 2) ≤ 0 := by linarith
    rw [← sub_nonpos, hsub hx1]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.le
      (mul_nonpos_of_nonpos_of_nonneg h₂ (sq_nonneg _))) (by positivity)
  -- 交点 u/(u - 2) は極小値をとる x = s より左にある
  have hws : u / (u - 2) ≤ s := by
    by_contra! h
    have := hf₂ ⟨h.le, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : u / (u - 2) < u)
    rw [(f_eq_f_iff hu hA hw1).2 (Or.inr rfl)] at this
    exact lt_irrefl _ this
  have hcont : ContinuousOn (f a) (Set.Icc (u / (u - 2)) u) :=
    (continuousOn_f a).mono fun x hx ↦ hw1.trans_le hx.1
  refine NyushiMath.area_closure_enclosed (S := curve a ∪ line (f a u)) (u := f a)
    (v := fun _ ↦ f a u) hcont continuousOn_const (by linarith) (fun x hx ↦ hle hx.1) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨-, h₁, h₂⟩ (⟨-, h⟩ | h)
    · exact h₁.ne' h
    · exact h₂.ne h
  · rintro ⟨x, y⟩ hx hy hS
    simp only [curve, line, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_and] at hS hx hy
    have h₁ : f a x < y := lt_of_le_of_ne hy.1 (Ne.symm (hS.1 (by linarith [hx.1])))
    have h₂ : y < f a u := lt_of_le_of_ne hy.2 hS.2
    refine ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, h₁, h₂⟩
    · rintro rfl
      rw [(f_eq_f_iff hu hA hw1).2 (Or.inr rfl)] at h₁
      exact lt_asymm h₁ h₂
    · rintro rfl
      exact lt_asymm h₁ h₂
  · rintro ⟨x, y⟩ hS hR
    simp only [curve, line, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hS
    obtain ⟨hS₁, hS₂⟩ := hS
    rcases lt_or_gt_of_ne hS₂ with hy | hy
    · -- 直線より下の点
      by_cases hxy : 1 < x ∧ f a x < y
      · -- 曲線より上の点は x > u にあり，右へ遠くへ行ける
        obtain ⟨hx, hfy⟩ := hxy
        have hxw : u / (u - 2) < x := by
          by_contra! h
          linarith [hge hx h]
        have hxu : u ≤ x := by
          by_contra! h
          exact hR ⟨⟨hxw, h⟩, hfy, hy⟩
        refine NyushiMath.not_isBounded_connectedComponentIn_of_right ?_
        rintro ⟨x', y'⟩ (⟨-, h'⟩ | h') hq
        · simp only at h' hq ⊢
          by_contra! hle'
          have := hf₃.antitoneOn hxu (hxu.trans hle') hle'
          linarith
        · simp only [line, Set.mem_ofPred_eq] at h' hq
          exact absurd (hq.symm.trans h') hS₂
      · -- 曲線より下の点と，x ≤ 1 の点は，下へ遠くへ行ける
        refine NyushiMath.not_isBounded_connectedComponentIn_of_below ?_
        rintro ⟨x', y'⟩ (⟨h1, h'⟩ | h') hq
        · simp only at h1 h' hq ⊢
          subst hq
          have h2 := not_lt.1 fun h ↦ hxy ⟨h1, h⟩
          rw [h']
          exact lt_of_le_of_ne h2 (hS₁ h1)
        · simp only [line, Set.mem_ofPred_eq] at h' ⊢
          rwa [h']
    · -- 直線より上の点
      by_cases hxy : 1 < x ∧ y < f a x
      · -- 曲線より下の点は x < u/(u - 2) にあり，左へ遠くへ行ける
        obtain ⟨hx, hfy⟩ := hxy
        have hxw : x ≤ u / (u - 2) := by
          by_contra! h
          linarith [hle h.le]
        refine NyushiMath.not_isBounded_connectedComponentIn_of_left ?_
        rintro ⟨x', y'⟩ (⟨h1, h'⟩ | h') hq
        · simp only at h1 h' hq ⊢
          by_contra! hle'
          have := hf₁.antitoneOn ⟨h1, by linarith⟩ ⟨hx, by linarith⟩ hle'
          linarith
        · simp only [line, Set.mem_ofPred_eq] at h' hq
          exact absurd (hq.symm.trans h') hS₂
      · -- 曲線より上の点と，x ≤ 1 の点は，上へ遠くへ行ける
        refine NyushiMath.not_isBounded_connectedComponentIn_of_above ?_
        rintro ⟨x', y'⟩ (⟨h1, h'⟩ | h') hq
        · simp only at h1 h' hq ⊢
          subst hq
          have h2 := not_lt.1 fun h ↦ hxy ⟨h1, h⟩
          rw [h']
          exact lt_of_le_of_ne h2 (Ne.symm (hS₁ h1))
        · simp only [line, Set.mem_ofPred_eq] at h' ⊢
          rwa [h']

/-- 1 < p ≤ q のとき
∫_p^q (c - f(x)) dx = [cx - log(x - 1) - a/x]_p^q。 -/
theorem integral_sub_f (a c : ℝ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    ∫ x in p..q, (c - f a x) =
      (c * q - log (q - 1) - a / q) - (c * p - log (p - 1) - a / p) := by
  have hmem {x : ℝ} (hx : x ∈ Set.uIcc p q) : 1 < x := by
    rw [Set.uIcc_of_le hpq] at hx
    exact hp.trans_le hx.1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ c * x - log (x - 1) - a / x) (fun x hx ↦ ?_)
    (continuousOn_const.sub ((continuousOn_f a).mono fun x hx ↦ hmem hx)).intervalIntegrable
  have h₁ : x - 1 ≠ 0 := by linarith [hmem hx]
  have h₀ : x ≠ 0 := by linarith [hmem hx]
  convert! (((hasDerivAt_id x).const_mul c).sub (((hasDerivAt_id x).sub_const 1).log h₁)).sub
    ((hasDerivAt_const x a).fun_div (hasDerivAt_id x) h₀) using 1
  simp only [f, id_eq]
  field_simp
  ring

/-- (1) の a = 4 について，A(3 + √5) = 4。 -/
theorem A_three_add_sqrt : A (3 + √5) = 4 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h₀ : 0 < √5 := by positivity
  rw [A, div_eq_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 (by linarith)))]
  linear_combination (√5 + 1) * h5

/-- a = 4 の極大値は f(3 + √5) = (5√5 - 11)/2。 -/
theorem f_three_add_sqrt : f 4 (3 + √5) = (5 * √5 - 11) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h₀ : 0 < √5 := by positivity
  rw [f_eq (by linarith) A_three_add_sqrt,
    div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 (by linarith))) two_ne_zero]
  linear_combination -(10 * √5 + 18) * h5

/-- 極大値をとる x = 3 + √5 に対するもう1つの解は (1 + √5)/2。 -/
theorem other_three_add_sqrt : (3 + √5) / (3 + √5 - 2) = (1 + √5) / 2 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h₀ : 0 < √5 := by positivity
  rw [div_eq_div_iff (by linarith) two_ne_zero]
  linear_combination -h5

/-- (2) a = 4 とする（(あ) の値を代入）。(う) f(x) が極大値をとる x は 3 + √5 だけで，
(え) 極大値は c = (5√5 - 11)/2。(お) 方程式 f(x) = c の解は x = 3 + √5，(1 + √5)/2。
(か)～(こ) 曲線 y = f(x) と直線 y = c で囲まれた部分の面積は
(-25 + 13√5)/2 + log((7 - 3√5)/2)。 -/
theorem part2 :
    {x | 1 < x ∧ IsLocalMax (f 4) x} = {3 + √5} ∧ f 4 (3 + √5) = (5 * √5 - 11) / 2 ∧
      {x | 1 < x ∧ f 4 x = (5 * √5 - 11) / 2} = {3 + √5, (1 + √5) / 2} ∧
      area 4 ((5 * √5 - 11) / 2) = (-25 + 13 * √5) / 2 + log ((7 - 3 * √5) / 2) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h₀ : 0 < √5 := by positivity
  have h₁ : 1 < √5 := by nlinarith
  have hu : 3 < 3 + √5 := by linarith
  refine ⟨?_, f_three_add_sqrt, ?_, ?_⟩
  · ext x
    rw [Set.mem_ofPred_eq, isLocalMax_iff (by norm_num), Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hA⟩
      exact strictMonoOn_A.injOn hx.le hu.le (hA.trans A_three_add_sqrt.symm)
    · rintro rfl
      exact ⟨hu, A_three_add_sqrt⟩
  · ext x
    rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← f_three_add_sqrt,
      ← other_three_add_sqrt]
    constructor
    · rintro ⟨hx, h⟩
      exact (f_eq_f_iff hu A_three_add_sqrt hx).1 h
    · intro h
      have hx : 1 < x := by
        rcases h with rfl | rfl
        · linarith
        · exact (other_mem hu).1
      exact ⟨hx, (f_eq_f_iff hu A_three_add_sqrt hx).2 h⟩
  · have hlog : log ((1 + √5) / 2 - 1) - log (3 + √5 - 1) = log ((7 - 3 * √5) / 2) := by
      rw [← log_div (by linarith) (by linarith)]
      congr 1
      rw [div_eq_div_iff (by linarith) two_ne_zero]
      linear_combination 3 * h5
    have e₁ : 4 / (3 + √5) = 3 - √5 := by
      rw [div_eq_iff (by linarith)]
      linear_combination h5
    have e₂ : 4 / ((1 + √5) / 2) = 2 * (√5 - 1) := by
      rw [div_eq_iff (by linarith)]
      linear_combination -h5
    rw [← f_three_add_sqrt, area_eq_integral hu A_three_add_sqrt, other_three_add_sqrt,
      integral_sub_f _ _ (by linarith) (by linarith), f_three_add_sqrt, e₁, e₂]
    linear_combination hlog + 5 / 4 * h5

/-- (3) (さ) f(x) が極値をもつための必要十分条件は a > 27/8。 -/
theorem part3 {a : ℝ} (_ha : 0 < a) : (∃ x, 1 < x ∧ IsLocalExtr (f a) x) ↔ 27 / 8 < a := by
  constructor
  · rintro ⟨x, hx, h⟩
    have hA := A_eq_of_isLocalExtr hx h
    by_contra! hle
    -- a ≤ 27/8 なら，f'(x) は x = 3 を除いて負で，f は減少し続ける
    have hanti : StrictAntiOn (f a) (Set.Ioi 1) := by
      refine NyushiMath.strictAntiOn_of_deriv_neg_of_finite (convex_Ioi 1) (continuousOn_f a)
        (Set.finite_singleton 3) ?_
      rintro y ⟨hy, hy3⟩
      rw [interior_Ioi, Set.mem_Ioi] at hy
      rw [deriv_f a hy]
      have h₀ : 0 < y := by linarith
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith [lt_A hy hy3])
    obtain ⟨p, hp1, hpx⟩ := exists_between hx
    have hanti' : StrictAntiOn (f a) (Set.Icc p (x + 1)) :=
      hanti.mono fun y hy ↦ hp1.trans_le hy.1
    rcases h with h | h
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn ⟨hpx.le, by linarith⟩ hanti' h
    · exact NyushiMath.not_isLocalMax_of_strictAntiOn ⟨hpx, by linarith⟩ hanti' h
  · intro ha
    obtain ⟨x, ⟨hx, h⟩, -⟩ := existsUnique_isLocalMax ha
    exact ⟨x, hx, Or.inr h⟩

/-- 係数比較のための補題：多項式 p について，p(A(x)) に x - 1 の十分大きいべきを掛けて分母を払うと，
x の多項式になる。 -/
theorem exists_eval_A_mul_pow (p : ℝ[X]) :
    ∃ (N : ℕ) (q : ℝ[X]), ∀ x, x ≠ 1 → p.eval (A x) * (x - 1) ^ N = q.eval x := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨N₁, q₁, h₁⟩ := h₁
    obtain ⟨N₂, q₂, h₂⟩ := h₂
    refine ⟨N₁ + N₂, q₁ * (X - 1) ^ N₂ + q₂ * (X - 1) ^ N₁, fun x hx ↦ ?_⟩
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_one, ← h₁ x hx, ← h₂ x hx]
    ring
  | monomial n c =>
    refine ⟨2 * n, C c * (C (1 / 2) * X ^ 3) ^ n, fun x hx ↦ ?_⟩
    have h₁ : x - 1 ≠ 0 := sub_ne_zero.2 hx
    simp only [eval_monomial, eval_mul, eval_pow, eval_C, eval_X]
    rw [pow_mul, mul_assoc, ← mul_pow, A]
    congr 2
    field_simp

/-- 係数比較のための補題：x > 3 で P(A(x))(x - 3)² + Q(A(x))(x - 3) + R(A(x)) = 0 なら，分母を払った
多項式が 0 なので，この等式はすべての x ≠ 1 で成り立つ。 -/
theorem eval_A_eq_zero {P Q R : ℝ[X]}
    (h : ∀ x, 3 < x → P.eval (A x) * (x - 3) ^ 2 + Q.eval (A x) * (x - 3) + R.eval (A x) = 0)
    {x : ℝ} (hx : x ≠ 1) :
    P.eval (A x) * (x - 3) ^ 2 + Q.eval (A x) * (x - 3) + R.eval (A x) = 0 := by
  obtain ⟨N₁, q₁, h₁⟩ := exists_eval_A_mul_pow P
  obtain ⟨N₂, q₂, h₂⟩ := exists_eval_A_mul_pow Q
  obtain ⟨N₃, q₃, h₃⟩ := exists_eval_A_mul_pow R
  let F : ℝ[X] := q₁ * (X - 1) ^ (N₂ + N₃) * (X - 3) ^ 2 + q₂ * (X - 1) ^ (N₁ + N₃) * (X - 3) +
    q₃ * (X - 1) ^ (N₁ + N₂)
  have hF (y : ℝ) (hy : y ≠ 1) : F.eval y = (P.eval (A y) * (y - 3) ^ 2 + Q.eval (A y) * (y - 3) +
      R.eval (A y)) * (y - 1) ^ (N₁ + N₂ + N₃) := by
    simp only [F, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_ofNat,
      ← h₁ y hy, ← h₂ y hy, ← h₃ y hy]
    ring
  have hF0 : F = 0 := by
    refine F.eq_zero_of_infinite_isRoot ((Set.Ioi_infinite (3 : ℝ)).mono fun y hy ↦ ?_)
    rw [Set.mem_Ioi] at hy
    rw [Set.mem_ofPred_eq, IsRoot, hF y (by linarith), h y hy, zero_mul]
  have := hF x hx
  rw [hF0, eval_zero, eq_comm] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (sub_ne_zero.2 hx))

/-- a > 27/8 のとき，A(x) = a を満たす x は，0 < x < 1，1 < x < 3，x > 3 のそれぞれにある。 -/
theorem exists_three_A_eq {a : ℝ} (ha : 27 / 8 < a) :
    ∃ r s u, 0 < r ∧ r < 1 ∧ 1 < s ∧ s < 3 ∧ 3 < u ∧ A r = a ∧ A s = a ∧ A u = a := by
  obtain ⟨s, u, hs, hs3, hu, hAs, hAu⟩ := exists_A_eq ha
  obtain ⟨r, hr, h⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
    (f := fun x ↦ x ^ 3 - 2 * a * (x - 1) ^ 2) (by fun_prop)
    (show (0 : ℝ) ∈ _ from ⟨by norm_num; linarith, by norm_num⟩)
  refine ⟨r, s, u, hr.1, hr.2, hs, hs3, hu, ?_, hAs, hAu⟩
  have h₁ : r - 1 ≠ 0 := by linarith [hr.2]
  rw [A, div_eq_iff (by positivity)]
  linarith

/-- 係数比較：a > 27/8 で P(a)t² + Q(a)t + R(a) = 0（t = g(a) - 3）が成り立つなら P = Q = R = 0。
等式は x = g(a) について x > 3 で成り立つから，すべての x ≠ 1 に広がる。各 a について A(x) = a となる
x は3個あるから，t の2次以下の方程式 P(a)t² + Q(a)t + R(a) = 0 が異なる3つの解をもつ。 -/
theorem eq_zero_of_eval_g {g : ℝ → ℝ} (hg : IsG g) {P Q R : ℝ[X]}
    (h : ∀ a, 27 / 8 < a →
      P.eval a * (g a - 3) ^ 2 + Q.eval a * (g a - 3) + R.eval a = 0) :
    P = 0 ∧ Q = 0 ∧ R = 0 := by
  have h' (x : ℝ) (hx : 3 < x) :
      P.eval (A x) * (x - 3) ^ 2 + Q.eval (A x) * (x - 3) + R.eval (A x) = 0 := by
    have ha := lt_A (by linarith) hx.ne'
    obtain ⟨hg3, hAg⟩ := (isLocalMax_iff ha).1 (hg _ ha)
    have := h _ ha
    rwa [strictMonoOn_A.injOn hg3.le hx.le hAg] at this
  have key (a : ℝ) (ha : 27 / 8 < a) : P.eval a = 0 ∧ Q.eval a = 0 ∧ R.eval a = 0 := by
    obtain ⟨r, s, u, -, hr, hs, hs3, hu, hAr, hAs, hAu⟩ := exists_three_A_eq ha
    have er := eval_A_eq_zero h' hr.ne
    have es := eval_A_eq_zero h' hs.ne'
    have eu := eval_A_eq_zero h' (x := u) (by linarith)
    rw [hAr] at er
    rw [hAs] at es
    rw [hAu] at eu
    have hrs : r - s ≠ 0 := by linarith
    have hru : r - u ≠ 0 := by linarith
    have hsu : s - u ≠ 0 := by linarith
    have d₁ : P.eval a * (r + s - 6) + Q.eval a = 0 := by
      apply mul_left_cancel₀ hrs
      linear_combination er - es
    have d₂ : P.eval a * (r + u - 6) + Q.eval a = 0 := by
      apply mul_left_cancel₀ hru
      linear_combination er - eu
    have hP : P.eval a = 0 := by
      apply mul_left_cancel₀ hsu
      linear_combination d₁ - d₂
    rw [hP] at d₁ er
    have hQ : Q.eval a = 0 := by linarith
    rw [hQ] at er
    exact ⟨hP, hQ, by linarith⟩
  have hinf := Set.Ioi_infinite (27 / 8 : ℝ)
  exact ⟨P.eq_zero_of_infinite_isRoot (hinf.mono fun a ha ↦ (key a ha).1),
    Q.eq_zero_of_infinite_isRoot (hinf.mono fun a ha ↦ (key a ha).2.1),
    R.eq_zero_of_infinite_isRoot (hinf.mono fun a ha ↦ (key a ha).2.2)⟩

/-- A(u) = a に u = t + 3 を代入すると t³ + (9 - 2a)t² + (27 - 8a)t + 27 - 8a = 0。 -/
theorem cubic_eq {a u : ℝ} (hu : 3 < u) (hA : A u = a) :
    (u - 3) ^ 3 + (9 - 2 * a) * (u - 3) ^ 2 + (27 - 8 * a) * (u - 3) + (27 - 8 * a) = 0 := by
  have h₁ : u - 1 ≠ 0 := by linarith
  rw [A, div_eq_iff (by positivity)] at hA
  linear_combination hA

/-- (4) (し)(す)(せ) g(a) - 3 が解となる3次方程式の係数。 -/
theorem coeff_iff {g : ℝ → ℝ} (hg : IsG g) (p q r : ℤ[X]) :
    (∀ a : ℝ, 27 / 8 < a →
      (g a - 3) ^ 3 + aeval a p * (g a - 3) ^ 2 + aeval a q * (g a - 3) + aeval a r = 0) ↔
        p = 9 - 2 * X ∧ q = 27 - 8 * X ∧ r = 27 - 8 * X := by
  have hc (a : ℝ) (ha : 27 / 8 < a) :=
    have h := (isLocalMax_iff ha).1 (hg a ha)
    cubic_eq h.1 h.2
  have h₂ (a : ℝ) : aeval a (9 - 2 * X : ℤ[X]) = 9 - 2 * a := by
    simp [map_ofNat (aeval a)]
  have h₈ (a : ℝ) : aeval a (27 - 8 * X : ℤ[X]) = 27 - 8 * a := by
    simp [map_ofNat (aeval a)]
  constructor
  · intro h
    have hinj := Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    have hev (P : ℤ[X]) (a : ℝ) : (P.map (Int.castRingHom ℝ)).eval a = aeval a P := by
      rw [← algebraMap_int_eq, eval_map_algebraMap]
    obtain ⟨hp, hq, hr⟩ := eq_zero_of_eval_g hg
      (P := (p - (9 - 2 * X)).map (Int.castRingHom ℝ))
      (Q := (q - (27 - 8 * X)).map (Int.castRingHom ℝ))
      (R := (r - (27 - 8 * X)).map (Int.castRingHom ℝ)) fun a ha ↦ by
        rw [hev, hev, hev, map_sub _ p, map_sub _ q, map_sub _ r, h₂, h₈]
        linear_combination h a ha - hc a ha
    rw [← Polynomial.map_zero (Int.castRingHom ℝ)] at hp hq hr
    exact ⟨sub_eq_zero.1 (hinj hp), sub_eq_zero.1 (hinj hq), sub_eq_zero.1 (hinj hr)⟩
  · rintro ⟨rfl, rfl, rfl⟩ a ha
    rw [h₂, h₈]
    exact hc a ha

/-- a → 27/8 + 0 のとき g(a) → 3（A は x ≥ 3 で増加するので，A(g(a)) = a < A(3 + ε) なら
g(a) < 3 + ε）。 -/
theorem tendsto_g {g : ℝ → ℝ} (hg : IsG g) : Tendsto g (𝓝[>] (27 / 8)) (𝓝 3) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact hb.trans ((isLocalMax_iff ha).1 (hg a ha)).1
  · have hAb : 27 / 8 < A b := lt_A (by linarith) hb.ne'
    filter_upwards [Ioo_mem_nhdsGT hAb] with a ha
    obtain ⟨hg3, hAg⟩ := (isLocalMax_iff ha.1).1 (hg a ha.1)
    exact (strictMonoOn_A.lt_iff_lt hg3.le hb.le).1 (hAg.trans_lt ha.2)

/-- A(u) = a（u > 3）のとき，a - 27/8 = (u - 3)²(4u - 3)/(8(u - 1)²)。 -/
theorem sub_eq {a u : ℝ} (hu : 3 < u) (hA : A u = a) :
    a - 27 / 8 = (u - 3) ^ 2 * (4 * u - 3) / (8 * (u - 1) ^ 2) := by
  have h₁ : u - 1 ≠ 0 := by linarith
  rw [← hA, A]
  field_simp
  ring

/-- A(u) = a（u > 3）のとき，(u - 3)/√(a - 27/8) = 2√2(u - 1)/√(4u - 3)。 -/
theorem sub_div_sqrt {a u : ℝ} (hu : 3 < u) (hA : A u = a) :
    (u - 3) / √(a - 27 / 8) = 2 * √2 * (u - 1) / √(4 * u - 3) := by
  have h₁ : 0 < u - 1 := by linarith
  have h₃ : 0 < u - 3 := by linarith
  have h₄ : 0 < 4 * u - 3 := by linarith
  have h₈ : √(8 * (u - 1) ^ 2) = 2 * √2 * (u - 1) := by
    rw [show 8 * (u - 1) ^ 2 = (2 * (u - 1)) ^ 2 * 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  rw [sub_eq hu hA, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq h₃.le, h₈]
  field_simp

/-- (4) (そ) a → 27/8 + 0 のとき (g(a) - 3)/√(a - 27/8) → 4√2/3。 -/
theorem tendsto_g_div {g : ℝ → ℝ} (hg : IsG g) :
    Tendsto (fun a ↦ (g a - 3) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (4 * √2 / 3)) := by
  have hc : ContinuousAt (fun u : ℝ ↦ 2 * √2 * (u - 1) / √(4 * u - 3)) 3 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have h9 : √(4 * 3 - 3) = 3 := by
    rw [show (4 * 3 - 3 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h := hc.tendsto.comp (tendsto_g hg)
  simp only [h9] at h
  rw [show 2 * √2 * (3 - 1) / 3 = 4 * √2 / 3 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨hg3, hAg⟩ := (isLocalMax_iff ha).1 (hg a ha)
  exact (sub_div_sqrt hg3 hAg).symm

/-- (4) の h について，h(a) = g(a)/(g(a) - 2)。 -/
theorem h_eq {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) {a : ℝ} (ha : 27 / 8 < a) :
    h a = g a / (g a - 2) := by
  obtain ⟨hg3, hAg⟩ := (isLocalMax_iff ha).1 (hg a ha)
  obtain ⟨h1, hne, he⟩ := hh a ha
  exact ((f_eq_f_iff hg3 hAg h1).1 he).resolve_left hne

/-- (4) (た) a → 27/8 + 0 のとき (h(a) - 3)/√(a - 27/8) → -8√2/3
（h(a) - 3 = -2(g(a) - 3)/(g(a) - 2)）。 -/
theorem tendsto_h_div {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) :
    Tendsto (fun a ↦ (h a - 3) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (-(8 * √2 / 3))) := by
  have h₁ := ((tendsto_const_nhds (x := (-2 : ℝ))).div ((tendsto_g hg).sub_const 2)
    (by norm_num)).mul (tendsto_g_div hg)
  rw [show -2 / (3 - 2) * (4 * √2 / 3) = -(8 * √2 / 3) by ring] at h₁
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have h₂ : g a - 2 ≠ 0 := by linarith [((isLocalMax_iff ha).1 (hg a ha)).1]
  rw [h_eq hg hh ha, show g a / (g a - 2) - 3 = -2 / (g a - 2) * (g a - 3) by field_simp; ring]
  simp only [Pi.div_apply]
  ring

/-- a → 27/8 + 0 のとき h(a) → 3（h(a) = g(a)/(g(a) - 2)）。 -/
theorem tendsto_h {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) :
    Tendsto h (𝓝[>] (27 / 8)) (𝓝 3) := by
  have h₁ := (tendsto_g hg).div ((tendsto_g hg).sub_const 2) (by norm_num)
  rw [show (3 : ℝ) / (3 - 2) = 3 by norm_num] at h₁
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (h_eq hg hh ha).symm

/-- a → 27/8 + 0 のとき (g(a) - h(a))/√(a - 27/8) → 4√2。 -/
theorem tendsto_g_sub_h_div {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) :
    Tendsto (fun a ↦ (g a - h a) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (4 * √2)) := by
  have h₁ := (tendsto_g_div hg).sub (tendsto_h_div hg hh)
  rw [show 4 * √2 / 3 - -(8 * √2 / 3) = 4 * √2 by ring] at h₁
  refine h₁.congr fun a ↦ ?_
  ring

/-- 面積の評価：w = u/(u - 2)，c = f(u) とおくと，w ≤ x ≤ u で w²(w - 1) ≤ x²(x - 1) ≤ u²(u - 1) だから
c(u - w)⁴/(12u²(u - 1)) ≤ S ≤ c(u - w)⁴/(12w²(w - 1))。 -/
theorem area_bounds {a u w : ℝ} (hu : 3 < u) (hA : A u = a) (hw : w = u / (u - 2)) :
    f a u / (12 * (u ^ 2 * (u - 1))) * (u - w) ^ 4 ≤ area a (f a u) ∧
      area a (f a u) ≤ f a u / (12 * (w ^ 2 * (w - 1))) * (u - w) ^ 4 := by
  have hc := f_pos hu hA
  obtain ⟨hw1, hw3⟩ := other_mem hu
  rw [← hw] at hw1 hw3
  have hwu : w ≤ u := by linarith
  have hw₁ : 0 < w - 1 := by linarith
  have hu₁ : 0 < u - 1 := by linarith
  have hint : IntervalIntegrable (fun x ↦ f a u - f a x) volume w u := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.sub ((continuousOn_f a).mono ?_))
    rw [Set.uIcc_of_le hwu]
    exact fun x hx ↦ hw1.trans_le hx.1
  -- ∫ k(x - w)(x - u)² dx = k(u - w)⁴/12
  have hk (k : ℝ) : ∫ x in w..u, f a u / k * ((x - w) * (x - u) ^ 2) =
      f a u / (12 * k) * (u - w) ^ 4 := by
    rw [intervalIntegral.integral_const_mul, NyushiMath.integral_sub_mul_sub_sq]
    ring
  rw [area_eq_integral hu hA, ← hw, ← hk, ← hk]
  constructor <;>
    refine intervalIntegral.integral_mono_on hwu ?_ ?_ fun x hx ↦ ?_
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact hint
  · have hx₁ : 0 < x - 1 := by linarith [hx.1]
    have hx₂ : 0 ≤ x - w := by linarith [hx.1]
    rw [sub_f_eq hu hA (by linarith), ← hw, div_mul_eq_mul_div]
    have hx₀ : 0 < x := by linarith [hx.1]
    have hx₃ : x ≤ u := hx.2
    gcongr
  · exact hint
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · have hx₁ : 0 < x - 1 := by linarith [hx.1]
    have hx₂ : 0 ≤ x - w := by linarith [hx.1]
    rw [sub_f_eq hu hA (by linarith), ← hw, div_mul_eq_mul_div]
    have hx₃ : w ≤ x := hx.1
    gcongr

/-- a → 27/8 + 0 のとき f(g(a)) → 1/8。 -/
theorem tendsto_f_g {g : ℝ → ℝ} (hg : IsG g) :
    Tendsto (fun a ↦ f a (g a)) (𝓝[>] (27 / 8)) (𝓝 (1 / 8)) := by
  have h₁ := ((tendsto_g hg).sub_const 2).div
    ((((tendsto_g hg).sub_const 1).pow 2).const_mul 2) (by norm_num)
  rw [show ((3 : ℝ) - 2) / (2 * (3 - 1) ^ 2) = 1 / 8 by norm_num] at h₁
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨hg3, hAg⟩ := (isLocalMax_iff ha).1 (hg a ha)
  exact (f_eq hg3 hAg).symm

/-- y(a) → 3 のとき，f(g(a))/(12y²(y - 1))·((g(a) - h(a))/√(a - 27/8))⁴ → 16/27
（はさみうちの両辺の極限）。 -/
theorem tendsto_bound {g h y : ℝ → ℝ} (hg : IsG g) (hh : IsH g h)
    (hy : Tendsto y (𝓝[>] (27 / 8)) (𝓝 3)) :
    Tendsto (fun a ↦ f a (g a) / (12 * (y a ^ 2 * (y a - 1))) *
      ((g a - h a) / √(a - 27 / 8)) ^ 4) (𝓝[>] (27 / 8)) (𝓝 (16 / 27)) := by
  have h₁ := ((tendsto_f_g hg).div (((hy.pow 2).mul (hy.sub_const 1)).const_mul 12)
    (by norm_num)).mul ((tendsto_g_sub_h_div hg hh).pow 4)
  have h2 : √2 ^ 4 = 4 := by
    rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_pow, h2] at h₁
  convert! h₁ using 2
  norm_num

/-- a > 27/8 のとき k·d⁴/(a - 27/8)² = k(d/√(a - 27/8))⁴。 -/
theorem mul_pow_div_sq {a : ℝ} (ha : 27 / 8 < a) (k d : ℝ) :
    k * d ^ 4 / (a - 27 / 8) ^ 2 = k * (d / √(a - 27 / 8)) ^ 4 := by
  rw [div_pow, show √(a - 27 / 8) ^ 4 = (√(a - 27 / 8) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (by linarith), mul_div_assoc]

/-- (4) (ち) a → 27/8 + 0 のとき S(a)/(a - 27/8)² → 16/27（面積の評価とはさみうちの原理）。 -/
theorem tendsto_area_div {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) :
    Tendsto (fun a ↦ area a (f a (g a)) / (a - 27 / 8) ^ 2) (𝓝[>] (27 / 8))
      (𝓝 (16 / 27)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_bound hg hh (tendsto_g hg))
    (tendsto_bound hg hh (tendsto_h hg hh)) ?_ ?_
  all_goals
    filter_upwards [self_mem_nhdsWithin] with a ha
    obtain ⟨hg3, hAg⟩ := (isLocalMax_iff ha).1 (hg a ha)
    obtain ⟨hl, hr⟩ := area_bounds hg3 hAg (h_eq hg hh ha)
    rw [← mul_pow_div_sq ha]
    gcongr

/-- (4) (し)(す)(せ) a > α = 27/8 で g(a) - 3 が解となる方程式 t³ + p(a)t² + q(a)t + r(a) = 0
（p，q，r は整数を係数とする多項式）は t³ + (9 - 2a)t² + (27 - 8a)t + 27 - 8a = 0 に限る。
a → α + 0 のとき，(そ) (g(a) - 3)/√(a - α) → 4√2/3，(た) (h(a) - 3)/√(a - α) → -8√2/3，
(ち) 曲線 y = f(x) と直線 y = f(g(a)) で囲まれた部分の面積 S(a) について S(a)/(a - α)² → 16/27。 -/
theorem part4 {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) :
    (∀ p q r : ℤ[X],
      (∀ a : ℝ, 27 / 8 < a →
        (g a - 3) ^ 3 + aeval a p * (g a - 3) ^ 2 + aeval a q * (g a - 3) + aeval a r = 0) ↔
          p = 9 - 2 * X ∧ q = 27 - 8 * X ∧ r = 27 - 8 * X) ∧
      Tendsto (fun a ↦ (g a - 3) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (4 * √2 / 3)) ∧
      Tendsto (fun a ↦ (h a - 3) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (-(8 * √2 / 3))) ∧
      Tendsto (fun a ↦ area a (f a (g a)) / (a - 27 / 8) ^ 2) (𝓝[>] (27 / 8)) (𝓝 (16 / 27)) := by
  exact ⟨coeff_iff hg, tendsto_g_div hg, tendsto_h_div hg hh, tendsto_area_div hg hh⟩

/-! ### 別解 -/

namespace Alt.DoubleRoot

/-- f(x) = (x² - ax + a)/(x²(x - 1))（x > 1）。 -/
theorem f_eq_div (a : ℝ) {x : ℝ} (hx : 1 < x) :
    f a x = (x ^ 2 - a * x + a) / (x ^ 2 * (x - 1)) := by
  have h₁ : x - 1 ≠ 0 := by linarith
  have h₀ : x ≠ 0 := by linarith
  rw [f]
  field_simp
  ring

/-- 曲線 y = H(x)/G(x) が x = t で x 軸と接することは，分子 H(x) について H(t) = H'(t) = 0 と同値
（G(t) ≠ 0。H(t) = 0 なら商の微分法から (H/G)'(t) = H'(t)/G(t)）。 -/
theorem div_eq_zero_and_deriv_eq_zero_iff {H G : ℝ → ℝ} {H' G' t : ℝ} (hH : HasDerivAt H H' t)
    (hG : HasDerivAt G G' t) (h0 : G t ≠ 0) :
    H t / G t = 0 ∧ deriv (fun x ↦ H x / G x) t = 0 ↔ H t = 0 ∧ H' = 0 := by
  rw [(hH.fun_div hG h0).deriv, div_eq_zero_iff, or_iff_left h0, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 h0)]
  refine and_congr_right fun h ↦ ?_
  rw [h, zero_mul, sub_zero, mul_eq_zero, or_iff_left h0]

/-- (1) 別解（分子の重解）：f(x) の分子 x² - ax + a が x = t を重解にもつ条件を求める。 -/
theorem part1 {a : ℝ} (ha : 0 < a) (t : ℝ) : IsTangentAt a t ↔ a = 4 ∧ t = 2 := by
  rw [IsTangentAt, tangent_eq_line_zero_iff]
  -- t > 1 では，接する条件は t² - at + a = 0 かつ 2t - a = 0
  have key (ht : 1 < t) :
      f a t = 0 ∧ deriv (f a) t = 0 ↔ t ^ 2 - a * t + a = 0 ∧ 2 * t - a = 0 := by
    have hH : HasDerivAt (fun x ↦ x ^ 2 - a * x + a) (2 * t - a) t := by
      simpa using ((hasDerivAt_pow 2 t).fun_sub ((hasDerivAt_id t).const_mul a)).add_const a
    have hG : HasDerivAt (fun x ↦ x ^ 2 * (x - 1)) (2 * t * (t - 1) + t ^ 2) t := by
      simpa using (hasDerivAt_pow 2 t).fun_mul ((hasDerivAt_id t).sub_const 1)
    have hd : deriv (f a) t = deriv (fun x ↦ (x ^ 2 - a * x + a) / (x ^ 2 * (x - 1))) t := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds ht] with x hx using f_eq_div a hx
    rw [f_eq_div a ht, hd]
    exact div_eq_zero_and_deriv_eq_zero_iff hH hG
      (mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith))
  constructor
  · rintro ⟨ht, h⟩
    obtain ⟨h₁, h₂⟩ := (key ht).1 h
    -- a = 2t を代入して -t² + 2t = 0
    have h₃ : t * (t - 2) = 0 := by linear_combination (t - 1) * h₂ - h₁
    have h₄ : t = 2 := by linarith [(mul_eq_zero.1 h₃).resolve_left (by linarith)]
    exact ⟨by linarith, h₄⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by norm_num, (key (by norm_num)).2 (by norm_num)⟩

end Alt.DoubleRoot

namespace Alt.Substitution

/-- w = u/(u - 2)，d = u - w とおき，x = w + ds と置換すると
S/d⁴ = ∫_0^1 f(u)s(s - 1)²/(x²(x - 1)) ds（区間の幅の縮みを取り出す）。 -/
theorem area_eq_mul_integral {a u w : ℝ} (hu : 3 < u) (hA : A u = a) (hw : w = u / (u - 2)) :
    area a (f a u) = (∫ s in (0 : ℝ)..1, f a u * (s * (s - 1) ^ 2) /
      ((w + (u - w) * s) ^ 2 * (w + (u - w) * s - 1))) * (u - w) ^ 4 := by
  obtain ⟨hw1, hw3⟩ := other_mem hu
  rw [← hw] at hw1 hw3
  have hd : 0 < u - w := by linarith
  have h := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1)
    (f := fun x ↦ f a u - f a x) (u - w) w
  rw [show w + (u - w) * 0 = w by ring, show w + (u - w) * 1 = u by ring] at h
  rw [area_eq_integral hu hA, ← hw, ← h, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hx : 1 < w + (u - w) * s := by nlinarith [mul_nonneg hd.le hs.1]
  rw [sub_f_eq hu hA hx, ← hw]
  ring

/-- c → 1/8，w → 3，u → 3 のとき，∫_0^1 cs(s - 1)²/(x²(x - 1)) ds（x = w + (u - w)s）は，極限と積分を
入れ換えて，∫_0^1 s(s - 1)²/144 ds = 1/1728 に収束する。 -/
theorem tendsto_integral {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) :
    Tendsto (fun a ↦ ∫ s in (0 : ℝ)..1, f a (g a) * (s * (s - 1) ^ 2) /
      ((h a + (g a - h a) * s) ^ 2 * (h a + (g a - h a) * s - 1)))
      (𝓝[>] (27 / 8)) (𝓝 (1 / 1728)) := by
  have hval : ∫ s in (0 : ℝ)..1, 1 / 8 * (s * (s - 1) ^ 2) /
      ((3 + (3 - 3) * s) ^ 2 * (3 + (3 - 3) * s - 1)) = 1 / 1728 := by
    have := NyushiMath.integral_sub_mul_sub_sq 0 1
    simp only [sub_zero] at this
    rw [show (fun s : ℝ ↦ 1 / 8 * (s * (s - 1) ^ 2) /
      ((3 + (3 - 3) * s) ^ 2 * (3 + (3 - 3) * s - 1))) = fun s ↦ 1 / 144 * (s * (s - 1) ^ 2) by
        ext s; ring, intervalIntegral.integral_const_mul, this]
    norm_num
  rw [← hval]
  -- a が 27/8 に近いとき，x ≥ 2 で被積分関数は 0 以上 1 以下
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_ ?_
    intervalIntegrable_const ?_
  · refine Eventually.of_forall fun a ↦ Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [self_mem_nhdsWithin, (tendsto_h hg hh).eventually (lt_mem_nhds
      (by norm_num : (2 : ℝ) < 3)), (tendsto_f_g hg).eventually (gt_mem_nhds
      (by norm_num : (1 / 8 : ℝ) < 1))] with a ha hh2 hf1
    obtain ⟨hg3, hAg⟩ := (isLocalMax_iff ha).1 (hg a ha)
    have hc := f_pos hg3 hAg
    have hh3 : h a < 3 := h_eq hg hh ha ▸ (other_mem hg3).2
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hx : 2 < h a + (g a - h a) * s := by
      nlinarith [mul_pos (by linarith : 0 < g a - h a) hs.1]
    have hs' : 0 ≤ s * (s - 1) ^ 2 := mul_nonneg hs.1.le (sq_nonneg _)
    have hs1 : s * (s - 1) ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2, sq_nonneg (s - 1)]
    have hden : 1 ≤ (h a + (g a - h a) * s) ^ 2 * (h a + (g a - h a) * s - 1) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hc.le hs') (by linarith))]
    have hnum := mul_le_mul hf1.le hs1 hs' zero_le_one
    rw [mul_one] at hnum
    exact div_le_one_of_le₀ (hnum.trans hden) (by linarith)
  · refine Eventually.of_forall fun s _ ↦ ?_
    have hx := (tendsto_h hg hh).add (((tendsto_g hg).sub (tendsto_h hg hh)).mul_const s)
    exact ((tendsto_f_g hg).mul_const _).div ((hx.pow 2).mul (hx.sub_const 1)) (by norm_num)

/-- (4) 別解（置換で積分区間を固定する）：(ち) の極限を，はさみうちによらず，x = h(a) + (g(a) - h(a))s と
置換して積分区間を 0 ≤ s ≤ 1 に固定し，極限と積分を入れ換えて求める。 -/
theorem part4 {g h : ℝ → ℝ} (hg : IsG g) (hh : IsH g h) :
    (∀ p q r : ℤ[X],
      (∀ a : ℝ, 27 / 8 < a →
        (g a - 3) ^ 3 + aeval a p * (g a - 3) ^ 2 + aeval a q * (g a - 3) + aeval a r = 0) ↔
          p = 9 - 2 * X ∧ q = 27 - 8 * X ∧ r = 27 - 8 * X) ∧
      Tendsto (fun a ↦ (g a - 3) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (4 * √2 / 3)) ∧
      Tendsto (fun a ↦ (h a - 3) / √(a - 27 / 8)) (𝓝[>] (27 / 8)) (𝓝 (-(8 * √2 / 3))) ∧
      Tendsto (fun a ↦ area a (f a (g a)) / (a - 27 / 8) ^ 2) (𝓝[>] (27 / 8)) (𝓝 (16 / 27)) := by
  refine ⟨coeff_iff hg, tendsto_g_div hg, tendsto_h_div hg hh, ?_⟩
  have h₁ := (tendsto_integral hg hh).mul ((tendsto_g_sub_h_div hg hh).pow 4)
  have h2 : √2 ^ 4 = 4 := by
    rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_pow, h2, show 1 / 1728 * ((4 : ℝ) ^ 4 * 4) = 16 / 27 by norm_num] at h₁
  refine h₁.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  obtain ⟨hg3, hAg⟩ := (isLocalMax_iff ha).1 (hg a ha)
  rw [area_eq_mul_integral hg3 hAg (h_eq hg hh ha), mul_pow_div_sq ha]

end Alt.Substitution

end NyushiMath.Keio.Y2026.Medicine.Problem04
