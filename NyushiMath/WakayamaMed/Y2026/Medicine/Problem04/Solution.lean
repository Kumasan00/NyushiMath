module

public import Mathlib
import NyushiMath.Lib.ComplexPlane
import NyushiMath.Lib.Trigonometric

/-!
# 和歌山県立医科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2026.Medicine.Problem04

open Complex Real
open scoped ComplexConjugate

/-- 複素数 w は実数である。 -/
def IsReal (w : ℂ) : Prop := ∃ x : ℝ, w = x

/-- 複素数 w が実数であるのは，w と共役複素数 w̄ が等しいとき。 -/
theorem isReal_iff_conj_eq (w : ℂ) : IsReal w ↔ conj w = w :=
  conj_eq_iff_real.symm

/-- z ≠ 0 のとき，z + 1/z が実数 ⇔ (|z|² - 1)(z - z̄) = 0 ⇔ |z| = 1 または z は実数。 -/
theorem isReal_add_one_div_iff {z : ℂ} (hz : z ≠ 0) :
    IsReal (z + 1 / z) ↔ ‖z‖ = 1 ∨ conj z = z := by
  have hz' : conj z ≠ 0 := (map_ne_zero _).2 hz
  have hd : z + 1 / z - conj (z + 1 / z) = (z * conj z - 1) * (z - conj z) / (z * conj z) := by
    rw [map_add, map_div₀, map_one]
    field_simp
    ring
  rw [isReal_iff_conj_eq, eq_comm, ← sub_eq_zero, hd, div_eq_zero_iff,
    or_iff_left (mul_ne_zero hz hz'), mul_eq_zero, sub_eq_zero, sub_eq_zero, mul_conj',
    eq_comm (a := z)]
  norm_cast
  rw [pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]

/-- z - z² が実数 ⇔ (z - z̄)(1 - z - z̄) = 0 ⇔ z は実数，または z の実部が 1/2。 -/
theorem isReal_sub_sq_iff (z : ℂ) : IsReal (z - z ^ 2) ↔ conj z = z ∨ z.re = 1 / 2 := by
  have hd : z - z ^ 2 - conj (z - z ^ 2) = (z - conj z) * (1 - (z + conj z)) := by
    rw [map_sub, map_pow]
    ring
  rw [isReal_iff_conj_eq, eq_comm, ← sub_eq_zero, hd, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    add_conj, eq_comm (a := z)]
  norm_cast
  refine or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- (1) z + 1/z が実数となるような複素数 z（z ≠ 0）全体は，原点を中心とする半径 1 の円周と，
原点を除く実軸の和集合である。 -/
theorem part1 :
    {z : ℂ | z ≠ 0 ∧ IsReal (z + 1 / z)} = {z | ‖z‖ = 1} ∪ {z | z.im = 0 ∧ z ≠ 0} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hz, h⟩
    exact ((isReal_add_one_div_iff hz).1 h).imp id fun h ↦ ⟨conj_eq_iff_im.1 h, hz⟩
  · rintro (h | ⟨h, hz⟩)
    · have hz : z ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
      exact ⟨hz, (isReal_add_one_div_iff hz).2 (.inl h)⟩
    · exact ⟨hz, (isReal_add_one_div_iff hz).2 (.inr (conj_eq_iff_im.2 h))⟩

/-- (2) z - z² が実数となるような複素数 z 全体は，実軸と，実部が 1/2 の点を通る虚軸に平行な直線の
和集合である。 -/
theorem part2 : {z : ℂ | IsReal (z - z ^ 2)} = {z | z.im = 0} ∪ {z | z.re = 1 / 2} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, isReal_sub_sq_iff, conj_eq_iff_im]

/-- 単位円上で実部が 1/2 の複素数は 1/2 ± (√3/2)i である（1/4 + a² = 1 を解く）。 -/
theorem norm_eq_one_and_re_eq_iff (z : ℂ) :
    ‖z‖ = 1 ∧ z.re = 1 / 2 ↔ z = 1 / 2 + √3 / 2 * I ∨ z = 1 / 2 - √3 / 2 * I := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₁ : z = 1 / 2 + √3 / 2 * I ↔ z.re = 1 / 2 ∧ z.im = √3 / 2 := by
    simp [Complex.ext_iff]
  have h₂ : z = 1 / 2 - √3 / 2 * I ↔ z.re = 1 / 2 ∧ z.im = -(√3 / 2) := by
    simp [Complex.ext_iff]
  rw [NyushiMath.norm_eq_iff_complex zero_le_one, one_pow, h₁, h₂, ← and_or_left, and_comm]
  refine and_congr_right fun hre ↦ ?_
  rw [← sq_eq_sq_iff_eq_or_eq_neg, hre, div_pow √3, hs]
  constructor <;> intro h <;> linarith

/-- (3) z + 1/z と z - z² がともに実数となるような複素数 z（z ≠ 0）は，1/2 ± (√3/2)i と 0 以外の
実数すべてである。 -/
theorem part3 :
    {z : ℂ | z ≠ 0 ∧ IsReal (z + 1 / z) ∧ IsReal (z - z ^ 2)} =
      {1 / 2 + √3 / 2 * I, 1 / 2 - √3 / 2 * I} ∪ {z | IsReal z ∧ z ≠ 0} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← norm_eq_one_and_re_eq_iff, isReal_iff_conj_eq z, isReal_sub_sq_iff]
  constructor
  · rintro ⟨hz, h₁, h₂⟩
    rw [isReal_add_one_div_iff hz] at h₁
    tauto
  · rintro (⟨h₁, h₂⟩ | ⟨h, hz⟩)
    · have hz : z ≠ 0 := norm_ne_zero_iff.1 (by rw [h₁]; exact one_ne_zero)
      exact ⟨hz, (isReal_add_one_div_iff hz).2 (.inl h₁), .inr h₂⟩
    · exact ⟨hz, (isReal_add_one_div_iff hz).2 (.inr h), .inl h⟩

/-- z + 1/z = √3（z ≠ 0）⇔ z² - √3 z + 1 = 0 ⇔ z = √3/2 ± (1/2)i。 -/
theorem add_one_div_eq_sqrt_three_iff (z : ℂ) :
    z ≠ 0 ∧ z + 1 / z = √3 ↔ z = √3 / 2 + 1 / 2 * I ∨ z = √3 / 2 - 1 / 2 * I := by
  have hs : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hquad : z ≠ 0 ∧ z + 1 / z = √3 ↔ z ^ 2 - √3 * z + 1 = 0 := by
    constructor
    · rintro ⟨hz, h⟩
      field_simp at h
      linear_combination h
    · intro h
      have hz : z ≠ 0 := by
        rintro rfl
        norm_num at h
      refine ⟨hz, ?_⟩
      field_simp
      linear_combination h
  have hfac : z ^ 2 - √3 * z + 1 =
      (z - (√3 / 2 + 1 / 2 * I)) * (z - (√3 / 2 - 1 / 2 * I)) := by
    linear_combination (-1 / 4 : ℂ) * hs + (1 / 4 : ℂ) * I_sq
  rw [hquad, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- √3/2 + (1/2)i の極形式は cos(π/6) + i sin(π/6)。 -/
theorem polar_pi_div_six :
    (Real.cos (π / 6) + Real.sin (π / 6) * I : ℂ) = √3 / 2 + 1 / 2 * I := by
  rw [Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

/-- √3/2 - (1/2)i の極形式は cos(11π/6) + i sin(11π/6)。 -/
theorem polar_eleven_pi_div_six :
    (Real.cos (11 * π / 6) + Real.sin (11 * π / 6) * I : ℂ) = √3 / 2 - 1 / 2 * I := by
  rw [NyushiMath.cos_eleven_pi_div_six, NyushiMath.sin_eleven_pi_div_six]
  push_cast
  ring

/-- ド・モアブルの定理より 1/(cos θ + i sin θ)² = cos(-2θ) + i sin(-2θ)。 -/
theorem one_div_polar_sq (θ : ℝ) :
    1 / (Real.cos θ + Real.sin θ * I : ℂ) ^ 2 =
      Real.cos (-2 * θ) + Real.sin (-2 * θ) * I := by
  have h := NyushiMath.cos_add_sin_mul_I_zpow θ (-2)
  rw [zpow_neg, ← one_div] at h
  exact_mod_cast h

/-- z = cos(π/6) + i sin(π/6) のとき，1/z² = cos(-π/3) + i sin(-π/3) = cos(5π/3) + i sin(5π/3)。 -/
theorem one_div_sq_pi_div_six :
    1 / (Real.cos (π / 6) + Real.sin (π / 6) * I : ℂ) ^ 2 =
      Real.cos (5 * π / 3) + Real.sin (5 * π / 3) * I := by
  rw [one_div_polar_sq, show 5 * π / 3 = -2 * (π / 6) + 2 * π by ring, Real.cos_add_two_pi,
    Real.sin_add_two_pi]

/-- z = cos(11π/6) + i sin(11π/6) のとき，1/z² = cos(-11π/3) + i sin(-11π/3) = cos(π/3) + i sin(π/3)。 -/
theorem one_div_sq_eleven_pi_div_six :
    1 / (Real.cos (11 * π / 6) + Real.sin (11 * π / 6) * I : ℂ) ^ 2 =
      Real.cos (π / 3) + Real.sin (π / 3) * I := by
  rw [one_div_polar_sq, show π / 3 = -2 * (11 * π / 6) + 2 * π + 2 * π by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- (4) z + 1/z = √3 となる複素数 z（z ≠ 0）と 1/z² の組 (z, 1/z²) は，極形式で
(cos(π/6) + i sin(π/6), cos(5π/3) + i sin(5π/3))，
(cos(11π/6) + i sin(11π/6), cos(π/3) + i sin(π/3)) の2組である。 -/
theorem part4 :
    {(z, w) : ℂ × ℂ | z ≠ 0 ∧ z + 1 / z = √3 ∧ w = 1 / z ^ 2} =
      {(Real.cos (π / 6) + Real.sin (π / 6) * I,
          Real.cos (5 * π / 3) + Real.sin (5 * π / 3) * I),
        (Real.cos (11 * π / 6) + Real.sin (11 * π / 6) * I,
          Real.cos (π / 3) + Real.sin (π / 3) * I)} := by
  ext ⟨z, w⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rw [← and_assoc, add_one_div_eq_sqrt_three_iff, ← polar_pi_div_six, ← polar_eleven_pi_div_six,
    or_and_right]
  refine or_congr (and_congr_right fun hz ↦ ?_) (and_congr_right fun hz ↦ ?_)
  · rw [hz, one_div_sq_pi_div_six]
  · rw [hz, one_div_sq_eleven_pi_div_six]

/-! ### 別解：z = x + yi とおく -/

namespace Alt.Cartesian

/-- 複素数 w が実数であるのは，虚部が 0 のとき。 -/
theorem isReal_iff_im_eq_zero (w : ℂ) : IsReal w ↔ w.im = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ofReal_im x
  · intro h
    exact ⟨w.re, Complex.ext (by simp) (by simp [h])⟩

/-- z = x + yi ≠ 0 のとき，z + 1/z の虚部は y - y/(x² + y²)。 -/
theorem im_add_one_div {z : ℂ} (hz : z ≠ 0) :
    (z + 1 / z).im = z.im - z.im / (z.re ^ 2 + z.im ^ 2) := by
  have hr : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have h := (normSq_pos.2 hz).ne'
    rw [normSq_apply, ← sq, ← sq] at h
    exact_mod_cast h
  -- 分母・分子に z の共役複素数 x - yi をかけて，1/z = (x - yi)/(x² + y²)
  have h : 1 / z = (starRingEnd ℂ) z / ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff hz hr, one_mul, ← normSq_eq_conj_mul_self, normSq_apply, ← sq, ← sq]
  rw [add_im, h, div_ofReal_im, conj_im]
  ring

/-- z = x + yi のとき，z - z² の虚部は y(1 - 2x)。 -/
theorem im_sub_sq (z : ℂ) : (z - z ^ 2).im = z.im * (1 - 2 * z.re) := by
  rw [sub_im, sq, mul_im]
  ring

/-- z = x + yi ≠ 0 のとき，z + 1/z が実数 ⇔ y(x² + y² - 1) = 0 ⇔ x² + y² = 1 または y = 0。 -/
theorem isReal_add_one_div_iff {z : ℂ} (hz : z ≠ 0) :
    IsReal (z + 1 / z) ↔ z.re ^ 2 + z.im ^ 2 = 1 ∨ z.im = 0 := by
  have hr : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    have h := (normSq_pos.2 hz).ne'
    rwa [normSq_apply, ← sq, ← sq] at h
  have hd : z.im - z.im / (z.re ^ 2 + z.im ^ 2) =
      (z.re ^ 2 + z.im ^ 2 - 1) * z.im / (z.re ^ 2 + z.im ^ 2) := by
    field_simp
  rw [isReal_iff_im_eq_zero, im_add_one_div hz, hd, div_eq_zero_iff, or_iff_left hr, mul_eq_zero,
    sub_eq_zero]

/-- (1) 別解（z = x + yi とおく）：z + 1/z が実数となるような複素数 z（z ≠ 0）全体は，原点を中心とする
半径 1 の円周と，原点を除く実軸の和集合である。 -/
theorem part1 :
    {z : ℂ | z ≠ 0 ∧ IsReal (z + 1 / z)} = {z | ‖z‖ = 1} ∪ {z | z.im = 0 ∧ z ≠ 0} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, NyushiMath.norm_eq_iff_complex zero_le_one, one_pow]
  constructor
  · rintro ⟨hz, h⟩
    exact ((isReal_add_one_div_iff hz).1 h).imp id fun h ↦ ⟨h, hz⟩
  · rintro (h | ⟨h, hz⟩)
    · have hz : z ≠ 0 := by
        rintro rfl
        norm_num at h
      exact ⟨hz, (isReal_add_one_div_iff hz).2 (.inl h)⟩
    · exact ⟨hz, (isReal_add_one_div_iff hz).2 (.inr h)⟩

/-- (2) 別解（z = x + yi とおく）：z - z² が実数となるような複素数 z 全体は，実軸と，実部が 1/2 の点を
通る虚軸に平行な直線の和集合である。 -/
theorem part2 : {z : ℂ | IsReal (z - z ^ 2)} = {z | z.im = 0} ∪ {z | z.re = 1 / 2} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  rw [isReal_iff_im_eq_zero, im_sub_sq, mul_eq_zero]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Alt.Cartesian

/-! ### 別解：(1) から |z| = 1 を導き，z = cos θ + i sin θ とおく -/

namespace Alt.Polar

/-- z + 1/z = √3 となる z は実数でない（実数 x では x² - √3 x + 1 = (x - √3/2)² + 1/4 > 0）ので，
(1) より |z| = 1。 -/
theorem norm_eq_one_of_add_one_div_eq {z : ℂ} (hz : z ≠ 0) (h : z + 1 / z = √3) : ‖z‖ = 1 := by
  refine ((isReal_add_one_div_iff hz).1 ⟨√3, h⟩).resolve_right fun hreal ↦ ?_
  obtain ⟨x, rfl⟩ := conj_eq_iff_real.1 hreal
  have hx : x ≠ 0 := ofReal_ne_zero.1 hz
  have h' : x + 1 / x = √3 := by exact_mod_cast h
  field_simp at h'
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith [sq_nonneg (x - √3 / 2)]

/-- z = cos θ + i sin θ のとき，1/z = cos θ - i sin θ だから z + 1/z = 2cos θ。 -/
theorem polar_add_one_div (θ : ℝ) :
    (Real.cos θ + Real.sin θ * I : ℂ) + 1 / (Real.cos θ + Real.sin θ * I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  have h := NyushiMath.cos_add_sin_mul_I_zpow θ (-1)
  rw [zpow_neg_one, ← one_div] at h
  rw [h]
  push_cast
  rw [neg_one_mul, Complex.cos_neg, Complex.sin_neg]
  ring

/-- 0 ≦ θ < 2π のとき，2cos θ = √3 ⇔ θ = π/6，11π/6。 -/
theorem two_mul_cos_eq_sqrt_three_iff {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * π)) :
    2 * Real.cos θ = √3 ↔ θ = π / 6 ∨ θ = 11 * π / 6 := by
  have hπ := Real.pi_pos
  rw [show 11 * π / 6 = 2 * π - π / 6 by ring,
    ← NyushiMath.cos_eq_cos_iff_Icc hθ ⟨by linarith, by linarith⟩, Real.cos_pi_div_six]
  constructor <;> intro h <;> linarith

/-- z + 1/z = √3（z ≠ 0）となる z は，cos(π/6) + i sin(π/6) と cos(11π/6) + i sin(11π/6)。 -/
theorem add_one_div_eq_sqrt_three_iff (z : ℂ) :
    z ≠ 0 ∧ z + 1 / z = √3 ↔ z = Real.cos (π / 6) + Real.sin (π / 6) * I ∨
      z = Real.cos (11 * π / 6) + Real.sin (11 * π / 6) * I := by
  have hπ := Real.pi_pos
  constructor
  · rintro ⟨hz, h⟩
    obtain ⟨θ, h₀, h₁, hθ⟩ := NyushiMath.exists_eq_polar_zero z
    rw [norm_eq_one_of_add_one_div_eq hz h, ofReal_one, one_mul] at hθ
    rw [hθ, polar_add_one_div, ofReal_inj, two_mul_cos_eq_sqrt_three_iff ⟨h₀, h₁.le⟩] at h
    rcases h with rfl | rfl
    · exact .inl hθ
    · exact .inr hθ
  · have key {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * π)) (h : θ = π / 6 ∨ θ = 11 * π / 6) :
        (Real.cos θ + Real.sin θ * I : ℂ) ≠ 0 ∧
          (Real.cos θ + Real.sin θ * I : ℂ) + 1 / (Real.cos θ + Real.sin θ * I) = √3 := by
      refine ⟨norm_ne_zero_iff.1 ?_, ?_⟩
      · have hn := NyushiMath.norm_polar zero_le_one θ
        rw [ofReal_one, one_mul] at hn
        rw [hn]
        exact one_ne_zero
      · rw [polar_add_one_div, (two_mul_cos_eq_sqrt_three_iff hθ).2 h]
    rintro (rfl | rfl)
    · exact key ⟨by linarith, by linarith⟩ (.inl rfl)
    · exact key ⟨by linarith, by linarith⟩ (.inr rfl)

/-- (4) 別解（|z| = 1 を導いて z = cos θ + i sin θ とおく）：z + 1/z = √3 となる複素数 z（z ≠ 0）と
1/z² の組 (z, 1/z²) は，極形式で (cos(π/6) + i sin(π/6), cos(5π/3) + i sin(5π/3))，
(cos(11π/6) + i sin(11π/6), cos(π/3) + i sin(π/3)) の2組である。 -/
theorem part4 :
    {(z, w) : ℂ × ℂ | z ≠ 0 ∧ z + 1 / z = √3 ∧ w = 1 / z ^ 2} =
      {(Real.cos (π / 6) + Real.sin (π / 6) * I,
          Real.cos (5 * π / 3) + Real.sin (5 * π / 3) * I),
        (Real.cos (11 * π / 6) + Real.sin (11 * π / 6) * I,
          Real.cos (π / 3) + Real.sin (π / 3) * I)} := by
  ext ⟨z, w⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  rw [← and_assoc, add_one_div_eq_sqrt_three_iff, or_and_right]
  refine or_congr (and_congr_right fun hz ↦ ?_) (and_congr_right fun hz ↦ ?_)
  · rw [hz, one_div_sq_pi_div_six]
  · rw [hz, one_div_sq_eleven_pi_div_six]

end Alt.Polar

end NyushiMath.WakayamaMed.Y2026.Medicine.Problem04
