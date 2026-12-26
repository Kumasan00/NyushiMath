module

public import Mathlib
import NyushiMath.Lib.ComplexPlane

/-!
# 東京慈恵会医科大学 2025年度入試 医学科 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2025.Medicine.Problem04

open scoped ComplexConjugate

/-- 条件：z は実数ではない複素数で，z + 1/(z - 1) は正の実数（虚部が 0 で，実部が正）。 -/
def Admissible (z : ℂ) : Prop :=
  z.im ≠ 0 ∧ (z + 1 / (z - 1)).im = 0 ∧ 0 < (z + 1 / (z - 1)).re

/-- 値の範囲を求める量 |1/(z - 1) - (z - z̄)/2 + 1|（z̄ は z に共役な複素数）。 -/
noncomputable def f (z : ℂ) : ℝ := ‖1 / (z - 1) - (z - conj z) / 2 + 1‖

/-- z - 1 = r(cos θ + i sin θ)（r > 0）とおくと，ド・モアブルの定理より
z + 1/(z - 1) = {1 + (r + 1/r)cos θ} + i(r - 1/r)sin θ。 -/
theorem add_one_div_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    1 + r * (Real.cos θ + Real.sin θ * Complex.I) +
        1 / (1 + r * (Real.cos θ + Real.sin θ * Complex.I) - 1) =
      ((1 + (r + 1 / r) * Real.cos θ : ℝ) : ℂ) +
        (((r - 1 / r) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  have h := NyushiMath.polar_zpow hr.ne' θ (-1)
  rw [zpow_neg_one, zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul, Real.cos_neg,
    Real.sin_neg] at h
  rw [add_sub_cancel_left, one_div, h]
  push_cast
  ring

/-- z - 1 = r(cos θ + i sin θ)（r > 0）とおくと，条件は r = 1，sin θ ≠ 0，cos θ > -1/2 と
同値。 -/
theorem admissible_polar_iff {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Admissible (1 + r * (Real.cos θ + Real.sin θ * Complex.I)) ↔
      r = 1 ∧ Real.sin θ ≠ 0 ∧ -1 / 2 < Real.cos θ := by
  have him : (1 + r * (Real.cos θ + Real.sin θ * Complex.I)).im = r * Real.sin θ := by
    rw [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im,
      Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add, zero_add]
  rw [Admissible, add_one_div_polar hr, him, Complex.add_im, Complex.add_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.im_ofReal_mul, Complex.re_ofReal_mul, Complex.I_im, Complex.I_re]
  constructor
  · rintro ⟨hs, h0, hpos⟩
    have hsin : Real.sin θ ≠ 0 := right_ne_zero_of_mul hs
    have hr1 : r - 1 / r = 0 := by
      rw [zero_add, mul_one] at h0
      exact (mul_eq_zero.1 h0).resolve_right hsin
    have hr2 : r = 1 := by
      field_simp at hr1
      nlinarith
    subst hr2
    exact ⟨rfl, hsin, by linarith⟩
  · rintro ⟨rfl, hsin, hcos⟩
    exact ⟨by simpa using hsin, by norm_num, by linarith⟩

/-- 条件をみたす z は，z = 1 + cos θ + i sin θ（sin θ ≠ 0，cos θ > -1/2）と表される数。 -/
theorem admissible_iff (z : ℂ) :
    Admissible z ↔ ∃ θ : ℝ, Real.sin θ ≠ 0 ∧ -1 / 2 < Real.cos θ ∧
      z = 1 + (Real.cos θ + Real.sin θ * Complex.I) := by
  constructor
  · intro hz
    have hz1 : z - 1 ≠ 0 := by
      intro h
      apply hz.1
      rw [sub_eq_zero.1 h, Complex.one_im]
    obtain ⟨θ, -, -, hθ⟩ := NyushiMath.exists_eq_polar_zero (z - 1)
    have hzθ : z = 1 + ‖z - 1‖ * (Real.cos θ + Real.sin θ * Complex.I) := by
      rw [← hθ]
      ring
    have h := hz
    rw [hzθ, admissible_polar_iff (norm_pos_iff.2 hz1)] at h
    refine ⟨θ, h.2.1, h.2.2, ?_⟩
    rw [h.1, Complex.ofReal_one, one_mul] at hzθ
    exact hzθ
  · rintro ⟨θ, hs, hc, rfl⟩
    have h := (admissible_polar_iff one_pos θ).2 ⟨rfl, hs, hc⟩
    rwa [Complex.ofReal_one, one_mul] at h

/-- z = 1 + cos θ + i sin θ のとき，
|1/(z - 1) - (z - z̄)/2 + 1|² = |1 + cos θ - 2i sin θ|² = -3cos² θ + 2cos θ + 5。 -/
theorem f_sq (θ : ℝ) :
    f (1 + (Real.cos θ + Real.sin θ * Complex.I)) ^ 2 =
      -3 * Real.cos θ ^ 2 + 2 * Real.cos θ + 5 := by
  have hinv : 1 / (1 + (Real.cos θ + Real.sin θ * Complex.I) - 1) =
      Real.cos θ - Real.sin θ * Complex.I := by
    have h := NyushiMath.cos_add_sin_mul_I_zpow θ (-1)
    rw [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul, Real.cos_neg, Real.sin_neg] at h
    rw [add_sub_cancel_left, one_div, h]
    push_cast
    ring
  have hval : 1 / (1 + (Real.cos θ + Real.sin θ * Complex.I) - 1) -
      (1 + (Real.cos θ + Real.sin θ * Complex.I) -
        conj (1 + (Real.cos θ + Real.sin θ * Complex.I))) / 2 + 1 =
      ((1 + Real.cos θ : ℝ) : ℂ) + ((-2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [hinv]
    simp only [map_add, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [f, hval, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination 4 * Real.sin_sq_add_cos_sq θ

/-- -1/2 < t < 1 における -3t² + 2t + 5 = -3(t - 1/3)² + 16/3 の値域は，13/4 より大きく 16/3 以下
の実数全体。 -/
theorem quadratic_range (s : ℝ) :
    (∃ t ∈ Set.Ioo (-1 / 2 : ℝ) 1, -3 * t ^ 2 + 2 * t + 5 = s) ↔
      s ∈ Set.Ioc (13 / 4 : ℝ) (16 / 3) := by
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (t - 1 / 3)]⟩
  · rintro ⟨hs1, hs2⟩
    have hnn : 0 ≤ (16 / 3 - s) / 3 := by linarith
    have hlt : √((16 / 3 - s) / 3) < 5 / 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    refine ⟨1 / 3 - √((16 / 3 - s) / 3), ⟨by linarith, ?_⟩, ?_⟩
    · linarith [Real.sqrt_nonneg ((16 / 3 - s) / 3)]
    · linear_combination -3 * Real.sq_sqrt hnn

/-- r ≧ 0 のとき，13/4 < r² ≦ 16/3 は √13/2 < r ≦ 4√3/3 と同値。 -/
theorem sq_mem_iff {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 ∈ Set.Ioc (13 / 4 : ℝ) (16 / 3) ↔ r ∈ Set.Ioc (√13 / 2) (4 * √3 / 3) := by
  have h1 : (√13 / 2) ^ 2 = 13 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : (4 * √3 / 3) ^ 2 = 16 / 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Set.mem_Ioc, Set.mem_Ioc, ← h1, ← h2, sq_lt_sq₀ (by positivity) hr,
    sq_le_sq₀ hr (by positivity)]

/-- z が条件をみたして動くとき，|1/(z - 1) - (z - z̄)/2 + 1|² は，
-1/2 < t < 1 における -3t² + 2t + 5 の値全体（t = cos θ）を動く。 -/
theorem exists_f_eq_iff {r : ℝ} (hr : 0 ≤ r) :
    (∃ z, Admissible z ∧ f z = r) ↔
      ∃ t ∈ Set.Ioo (-1 / 2 : ℝ) 1, -3 * t ^ 2 + 2 * t + 5 = r ^ 2 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, hs, hc, rfl⟩ := (admissible_iff z).1 hz
    refine ⟨Real.cos θ, ⟨hc, lt_of_le_of_ne (Real.cos_le_one θ) fun h ↦ hs ?_⟩, (f_sq θ).symm⟩
    exact Real.sin_eq_zero_iff_cos_eq.2 (Or.inl h)
  · rintro ⟨t, ⟨ht1, ht2⟩, ht⟩
    have hcos : Real.cos (Real.arccos t) = t := Real.cos_arccos (by linarith) ht2.le
    have hsin : Real.sin (Real.arccos t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 ht2)
        (Real.arccos_lt_pi.2 (by linarith))).ne'
    refine ⟨_, (admissible_iff _).2 ⟨Real.arccos t, hsin, by rwa [hcos], rfl⟩, ?_⟩
    refine (sq_eq_sq₀ (norm_nonneg _) hr).1 ?_
    exact (f_sq _).trans (by rw [hcos, ht])

/-- |1/(z - 1) - (z - z̄)/2 + 1| がとり得る値の範囲は，√13/2 より大きく 4√3/3 以下の実数全体。 -/
theorem main (r : ℝ) :
    (∃ z, Admissible z ∧ f z = r) ↔ r ∈ Set.Ioc (√13 / 2) (4 * √3 / 3) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (sq_mem_iff (norm_nonneg _)).1
      ((quadratic_range _).1 ((exists_f_eq_iff (norm_nonneg _)).1 ⟨z, hz, rfl⟩))
  · intro hr
    have hr0 : 0 ≤ r := (by positivity : 0 ≤ √13 / 2).trans hr.1.le
    exact (exists_f_eq_iff hr0).2 ((quadratic_range _).2 ((sq_mem_iff hr0).2 hr))

namespace Alt.Conjugate

/-- z が実数でないとき，z + 1/(z - 1) が実数であること（共役と等しいこと）は，
(z - 1)(z̄ - 1) = 1 と同値。 -/
theorem conj_eq_iff {z : ℂ} (hz : z.im ≠ 0) :
    conj (z + 1 / (z - 1)) = z + 1 / (z - 1) ↔ (z - 1) * (conj z - 1) = 1 := by
  have hzc : z - conj z ≠ 0 := fun h ↦ hz (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  have hz1 : z - 1 ≠ 0 := by
    intro h
    apply hz
    rw [sub_eq_zero.1 h, Complex.one_im]
  have hz2 : conj z - 1 ≠ 0 := by
    intro h
    apply hz1
    rw [← Complex.conj_conj z, sub_eq_zero.1 h, map_one, sub_self]
  have key : z + 1 / (z - 1) - conj (z + 1 / (z - 1)) =
      (z - conj z) * ((z - 1) * (conj z - 1) - 1) / ((z - 1) * (conj z - 1)) := by
    rw [map_add, map_div₀, map_sub, map_one]
    field_simp
    ring
  rw [eq_comm, ← sub_eq_zero, key, div_eq_zero_iff, or_iff_left (mul_ne_zero hz1 hz2),
    mul_eq_zero, or_iff_right hzc, sub_eq_zero]

/-- (z - 1)(z̄ - 1) = 1 のとき，1/(z - 1) = z̄ - 1。 -/
theorem one_div_sub_one {z : ℂ} (h : (z - 1) * (conj z - 1) = 1) :
    1 / (z - 1) = conj z - 1 :=
  (eq_div_of_mul_eq (left_ne_zero_of_mul_eq_one h) (by rw [mul_comm, h])).symm

/-- 条件は，z が実数でなく，(z - 1)(z̄ - 1) = 1（|z - 1| = 1）で，
z + z̄ - 1 > 0（z の実部が 1/2 より大きい）ことと同値。 -/
theorem admissible_iff (z : ℂ) :
    Admissible z ↔ z.im ≠ 0 ∧ (z - 1) * (conj z - 1) = 1 ∧ 1 / 2 < z.re := by
  rw [Admissible, ← Complex.conj_eq_iff_im]
  refine and_congr_right fun hz ↦ ?_
  rw [conj_eq_iff hz]
  refine and_congr_right fun h ↦ ?_
  rw [one_div_sub_one h, Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.one_re]
  constructor <;> intro h' <;> linarith

/-- z = x + yi とおくと，(z - 1)(z̄ - 1) = 1 は円の方程式 (x - 1)² + y² = 1 と同値。 -/
theorem circle_iff (z : ℂ) :
    (z - 1) * (conj z - 1) = 1 ↔ (z.re - 1) ^ 2 + z.im ^ 2 = 1 := by
  have h : (z - 1) * (conj z - 1) = (((z.re - 1) ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    rw [← map_one conj, ← map_sub, map_one, Complex.mul_conj, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    push_cast
    ring
  rw [h, Complex.ofReal_eq_one]

/-- (z - 1)(z̄ - 1) = 1 のとき，z の実部を x とすると，
|1/(z - 1) - (z - z̄)/2 + 1|² = |z̄ - (z - z̄)/2|² = -3(x - 1)² + 2(x - 1) + 5。 -/
theorem f_sq {z : ℂ} (h : (z - 1) * (conj z - 1) = 1) :
    f z ^ 2 = -3 * (z.re - 1) ^ 2 + 2 * (z.re - 1) + 5 := by
  have hval : conj z - 1 - (z - conj z) / 2 + 1 =
      (z.re : ℂ) + ((-2 * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [f, one_div_sub_one h, hval, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination 4 * (circle_iff z).1 h

/-- 別解（共役複素数）：|1/(z - 1) - (z - z̄)/2 + 1| がとり得る値の範囲は，√13/2 より大きく
4√3/3 以下の実数全体。 -/
theorem main (r : ℝ) :
    (∃ z, Admissible z ∧ f z = r) ↔ r ∈ Set.Ioc (√13 / 2) (4 * √3 / 3) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨him, h, hre⟩ := (admissible_iff z).1 hz
    refine (sq_mem_iff (norm_nonneg _)).1 ((quadratic_range _).1 ⟨z.re - 1, ⟨?_, ?_⟩,
      (f_sq h).symm⟩)
    · linarith
    · nlinarith [(circle_iff z).1 h, sq_pos_of_ne_zero him]
  · intro hr
    have hr0 : 0 ≤ r := (by positivity : 0 ≤ √13 / 2).trans hr.1.le
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := (quadratic_range _).2 ((sq_mem_iff hr0).2 hr)
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have h : ((⟨1 + t, √(1 - t ^ 2)⟩ : ℂ) - 1) * (conj (⟨1 + t, √(1 - t ^ 2)⟩ : ℂ) - 1) = 1 := by
      rw [circle_iff]
      linear_combination Real.sq_sqrt hpos.le
    refine ⟨⟨1 + t, √(1 - t ^ 2)⟩, (admissible_iff _).2
      ⟨(Real.sqrt_pos.2 hpos).ne', h, by linarith⟩, ?_⟩
    refine (sq_eq_sq₀ (norm_nonneg _) hr0).1 ?_
    refine (f_sq h).trans ?_
    rw [← ht]
    ring

end Alt.Conjugate

namespace Alt.RealQuadratic

/-- z が実数でなく，z + 1/(z - 1) が実数 k のとき，a = k + 1 とおいて分母を払うと
z² - az + a = 0（実数係数の2次方程式）。逆に，この方程式の虚数解 z は z + 1/(z - 1) = a - 1 を
みたす（z = 1 は解でないので，z - 1 で割ってよい）。 -/
theorem add_one_div_eq_iff {z : ℂ} (hz : z.im ≠ 0) (a : ℝ) :
    z + 1 / (z - 1) = ((a - 1 : ℝ) : ℂ) ↔ z ^ 2 - a * z + a = 0 := by
  have hz1 : z - 1 ≠ 0 := fun h ↦ hz (by rw [sub_eq_zero.1 h, Complex.one_im])
  rw [← sub_eq_zero, show z + 1 / (z - 1) - ((a - 1 : ℝ) : ℂ) = (z ^ 2 - a * z + a) / (z - 1) by
    push_cast
    field_simp
    ring, div_eq_zero_iff, or_iff_left hz1]

/-- 解と係数の関係：実数係数の2次方程式 z² - az + a = 0 が虚数解 z をもつとき，もう1つの解は z̄ で，
z + z̄ = a，z z̄ = a。 -/
theorem add_conj_and_mul_conj {z : ℂ} (hz : z.im ≠ 0) {a : ℝ} (h : z ^ 2 - a * z + a = 0) :
    z + conj z = a ∧ z * conj z = a := by
  have hc : conj z ^ 2 - a * conj z + a = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal, map_zero] using
      congrArg conj h
  have hne : z - conj z ≠ 0 := fun h ↦ hz (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  have hs : z + conj z = a := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hne)
    linear_combination h - hc
  exact ⟨hs, by linear_combination z * hs - h⟩

/-- z = x + yi とおくと x = a/2，y² = a - a²/4。 -/
theorem re_eq_and_im_sq {z : ℂ} (hz : z.im ≠ 0) {a : ℝ} (h : z ^ 2 - a * z + a = 0) :
    z.re = a / 2 ∧ z.im ^ 2 = a - a ^ 2 / 4 := by
  obtain ⟨hs, hp⟩ := add_conj_and_mul_conj hz h
  rw [Complex.add_conj, Complex.ofReal_inj] at hs
  rw [Complex.mul_conj, Complex.ofReal_inj, Complex.normSq_apply] at hp
  have hre : z.re = a / 2 := by linarith
  rw [hre] at hp
  exact ⟨hre, by linear_combination hp⟩

/-- 条件は，z が実数でなく，1 < a < 4 をみたすある実数 a について z² - az + a = 0 となることと同値。
a < 4 は判別式 a² - 4a が負であること，a > 1 は z + 1/(z - 1) = a - 1 > 0 から。 -/
theorem admissible_iff (z : ℂ) :
    Admissible z ↔ z.im ≠ 0 ∧ ∃ a ∈ Set.Ioo (1 : ℝ) 4, z ^ 2 - a * z + a = 0 := by
  refine and_congr_right fun hz ↦ ⟨fun ⟨h0, hpos⟩ ↦ ?_, fun ⟨a, ha, h⟩ ↦ ?_⟩
  · have h : z ^ 2 - ((z + 1 / (z - 1)).re + 1 : ℝ) * z + ((z + 1 / (z - 1)).re + 1 : ℝ) = 0 := by
      refine (add_one_div_eq_iff hz _).1 (Complex.ext ?_ ?_)
      · rw [Complex.ofReal_re, add_sub_cancel_right]
      · rw [h0, Complex.ofReal_im]
    refine ⟨_, ⟨by linarith, ?_⟩, h⟩
    have hD := (re_eq_and_im_sq hz h).2
    nlinarith [sq_pos_of_ne_zero hz]
  · rw [(add_one_div_eq_iff hz a).2 h, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by linarith [ha.1]⟩

/-- 1/(z - 1) = a - 1 - z = z̄ - 1 なので，|1/(z - 1) - (z - z̄)/2 + 1|² = |a/2 - 2i Im z|²
= a²/4 + 4(a - a²/4) = 4a - (3/4)a²。 -/
theorem f_sq {z : ℂ} (hz : z.im ≠ 0) {a : ℝ} (h : z ^ 2 - a * z + a = 0) :
    f z ^ 2 = 4 * a - 3 / 4 * a ^ 2 := by
  have hinv : 1 / (z - 1) = conj z - 1 := by
    have h1 := (add_one_div_eq_iff hz a).2 h
    push_cast at h1
    linear_combination h1 - (add_conj_and_mul_conj hz h).1
  obtain ⟨hre, him⟩ := re_eq_and_im_sq hz h
  have hval : conj z - 1 - (z - conj z) / 2 + 1 =
      ((a / 2 : ℝ) : ℂ) + ((-2 * z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp
      ring
  rw [f, hinv, hval, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination 4 * him

/-- 1 < a < 4 における 4a - (3/4)a² = -(3/4)(a - 8/3)² + 16/3 の値域は，13/4 より大きく 16/3 以下
の実数全体。 -/
theorem quadratic_range (s : ℝ) :
    (∃ a ∈ Set.Ioo (1 : ℝ) 4, 4 * a - 3 / 4 * a ^ 2 = s) ↔ s ∈ Set.Ioc (13 / 4 : ℝ) (16 / 3) := by
  constructor
  · rintro ⟨a, ⟨ha1, ha4⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (a - 8 / 3)]⟩
  · rintro ⟨hs1, hs2⟩
    have hnn : 0 ≤ 4 / 3 * (16 / 3 - s) := by linarith
    have hlt : √(4 / 3 * (16 / 3 - s)) < 5 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    refine ⟨8 / 3 - √(4 / 3 * (16 / 3 - s)), ⟨by linarith, ?_⟩, ?_⟩
    · linarith [Real.sqrt_nonneg (4 / 3 * (16 / 3 - s))]
    · linear_combination -3 / 4 * Real.sq_sqrt hnn

/-- 1 < a < 4 のとき判別式 a² - 4a は負で，z² - az + a = 0 は虚数解 a/2 + √(a - a²/4) i をもつ。 -/
theorem exists_root {a : ℝ} (ha : a ∈ Set.Ioo (1 : ℝ) 4) :
    ∃ z : ℂ, z.im ≠ 0 ∧ z ^ 2 - a * z + a = 0 := by
  have hpos : 0 < a - a ^ 2 / 4 := by nlinarith [ha.1, ha.2]
  refine ⟨⟨a / 2, √(a - a ^ 2 / 4)⟩, (Real.sqrt_pos.2 hpos).ne', ?_⟩
  apply Complex.ext
  · simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
    rw [← pow_two a]
    linear_combination -Real.mul_self_sqrt hpos.le
  · simp [pow_two]
    ring

/-- 別解（実数係数の2次方程式）：|1/(z - 1) - (z - z̄)/2 + 1| がとり得る値の範囲は，√13/2 より大きく
4√3/3 以下の実数全体。 -/
theorem main (r : ℝ) :
    (∃ z, Admissible z ∧ f z = r) ↔ r ∈ Set.Ioc (√13 / 2) (4 * √3 / 3) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨him, a, ha, h⟩ := (admissible_iff z).1 hz
    exact (sq_mem_iff (norm_nonneg _)).1 ((quadratic_range _).1 ⟨a, ha, (f_sq him h).symm⟩)
  · intro hr
    have hr0 : 0 ≤ r := (by positivity : 0 ≤ √13 / 2).trans hr.1.le
    obtain ⟨a, ha, har⟩ := (quadratic_range _).2 ((sq_mem_iff hr0).2 hr)
    obtain ⟨z, him, h⟩ := exists_root ha
    exact ⟨z, (admissible_iff z).2 ⟨him, a, ha, h⟩,
      (sq_eq_sq₀ (norm_nonneg _) hr0).1 ((f_sq him h).trans har)⟩

end Alt.RealQuadratic

end NyushiMath.Jikei.Y2025.Medicine.Problem04
