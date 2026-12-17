module

public import Mathlib
import NyushiMath.Lib.Circle

/-!
# 北海道大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem04

open ComplexConjugate

/-- 方程式 a|z - 1| = |(a - 2)z + a| を満たす複素数 z 全体の集合。 -/
def solutions (a : ℝ) : Set ℂ := {z | a * ‖z - 1‖ = ‖(a - 2) * z + a‖}

/-- a > 0 のとき，両辺は 0 以上なので，方程式は両辺を2乗した a²|z - 1|² = |(a - 2)z + a|² と
同値。 -/
theorem mem_solutions_iff_sq {a : ℝ} (ha : 0 < a) (z : ℂ) :
    z ∈ solutions a ↔ a ^ 2 * ‖z - 1‖ ^ 2 = ‖(a - 2) * z + a‖ ^ 2 := by
  rw [solutions, Set.mem_ofPred_eq, ← mul_pow, sq_eq_sq₀ (by positivity) (norm_nonneg _)]

/-- 共役複素数を使って展開すると，a²(z - 1)(z̄ - 1) - {(a - 2)z + a}{(a - 2)z̄ + a}
= 4(a - 1){z z̄ - (a/2)(z + z̄)}。 -/
theorem sq_sub_sq_eq (a : ℝ) (z : ℂ) :
    ((a ^ 2 * ‖z - 1‖ ^ 2 - ‖(a - 2) * z + a‖ ^ 2 : ℝ) : ℂ) =
      4 * (a - 1) * (z * conj z - a / 2 * (z + conj z)) := by
  push_cast
  rw [← Complex.mul_conj', ← Complex.mul_conj']
  simp only [map_sub, map_add, map_mul, map_one, Complex.conj_ofReal, map_ofNat]
  ring

/-- 平方完成：z z̄ - (a/2)(z + z̄) = |z - a/2|² - (a/2)²。 -/
theorem mul_conj_sub_eq (a : ℝ) (z : ℂ) :
    z * conj z - a / 2 * (z + conj z) = ((‖z - a / 2‖ ^ 2 - (a / 2) ^ 2 : ℝ) : ℂ) := by
  push_cast
  rw [← Complex.mul_conj']
  simp only [map_sub, map_div₀, Complex.conj_ofReal, map_ofNat]
  ring

/-- (1) a > 0，a ≠ 1 のとき，方程式を満たす z 全体の集合は，実軸上の 0 と a を直径の両端とする
円周（中心 a/2，半径 a/2）。 -/
theorem part1 (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) :
    solutions a = {z : ℂ | ‖z - a / 2‖ = a / 2} := by
  ext z
  have h4 : 4 * ((a : ℂ) - 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.2 (by exact_mod_cast ha1))
  rw [mem_solutions_iff_sq ha, Set.mem_ofPred_eq, ← sub_eq_zero, ← Complex.ofReal_eq_zero,
    sq_sub_sq_eq, mul_eq_zero, or_iff_right h4, mul_conj_sub_eq, Complex.ofReal_eq_zero,
    sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) (by positivity)]

/-- a = 1 のとき，方程式は |z - 1| = |-z + 1| となり，すべての複素数 z が満たす。 -/
theorem solutions_one : solutions 1 = Set.univ := by
  ext z
  simp only [solutions, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  push_cast
  rw [one_mul, show ((1 : ℂ) - 2) * z + 1 = -(z - 1) by ring, norm_neg]

/-- 原点中心，半径 R の円と，中心 a/2，半径 a/2 の円（原点を通る）が共有点をもつのは，
中心間の距離 a/2 について |R - a/2| ≤ a/2 ≤ R + a/2 のとき，すなわち R ≤ a のとき。 -/
theorem exists_mem_circles_iff {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    (∃ z : ℂ, ‖z‖ = R ∧ ‖z - a / 2‖ = a / 2) ↔ R ≤ a := by
  have h := NyushiMath.nonempty_sphere_inter_sphere_iff (E := ℂ) (by simp) (c₁ := 0)
    (c₂ := (a / 2 : ℂ)) hR (by positivity : 0 ≤ a / 2)
  have hd : dist (0 : ℂ) (a / 2 : ℂ) = a / 2 := by
    rw [dist_comm, dist_zero_right, show (a / 2 : ℂ) = ((a / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hd, abs_le] at h
  have hs : (∃ z : ℂ, ‖z‖ = R ∧ ‖z - a / 2‖ = a / 2) ↔
      (Metric.sphere (0 : ℂ) R ∩ Metric.sphere (a / 2 : ℂ) (a / 2)).Nonempty := by
    simp only [Set.Nonempty, Set.mem_inter_iff, mem_sphere_iff_norm, sub_zero]
  rw [hs, h]
  constructor
  · rintro ⟨⟨_, h₂⟩, _⟩
    linarith
  · intro h'
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- 0 < a < 6 のとき，両辺は 0 以上なので √(6 - a) ≤ a ⇔ 6 - a ≤ a² ⇔ (a + 3)(a - 2) ≥ 0
⇔ a ≥ 2。 -/
theorem sqrt_le_iff {a : ℝ} (ha : 0 < a) (ha6 : a < 6) : √(6 - a) ≤ a ↔ 2 ≤ a := by
  rw [← pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) ha.le two_ne_zero,
    Real.sq_sqrt (by linarith)]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- (2) a > 0 のとき，|z|² = 6 - a と a|z - 1| = |(a - 2)z + a| をともに満たす z が存在する
ような a の範囲は a = 1 または 2 ≤ a ≤ 6。 -/
theorem part2 (a : ℝ) (ha : 0 < a) :
    (∃ z : ℂ, ‖z‖ ^ 2 = 6 - a ∧ z ∈ solutions a) ↔ a = 1 ∨ (2 ≤ a ∧ a ≤ 6) := by
  rcases eq_or_ne a 1 with rfl | ha1
  · -- a = 1 のとき，|z|² = 5 を満たす z（たとえば √5）が条件を満たす。
    simp only [solutions_one, Set.mem_univ, and_true, true_or, iff_true]
    refine ⟨(√5 : ℝ), ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  -- a ≠ 1 のとき，(1) より方程式を満たす z は中心 a/2，半径 a/2 の円周上の点。
  rw [part1 a ha ha1]
  simp only [Set.mem_ofPred_eq, ha1, false_or]
  rcases lt_trichotomy a 6 with h6 | rfl | h6
  · -- 0 < a < 6 のとき，|z|² = 6 - a は原点中心，半径 √(6 - a) の円。
    have hR (z : ℂ) : ‖z‖ ^ 2 = 6 - a ↔ ‖z‖ = √(6 - a) := by
      constructor
      · intro h
        rw [← h, Real.sqrt_sq (norm_nonneg z)]
      · intro h
        rw [h, Real.sq_sqrt (by linarith)]
    simp_rw [hR]
    rw [exists_mem_circles_iff ha (Real.sqrt_nonneg _), sqrt_le_iff ha h6]
    exact ⟨fun h ↦ ⟨h, h6.le⟩, fun h ↦ h.1⟩
  · -- a = 6 のとき，|z|² = 0 より z = 0 で，これは方程式を満たす。
    refine iff_of_true ⟨0, ?_, ?_⟩ (by norm_num) <;> norm_num
  · -- a > 6 のとき，|z|² = 6 - a < 0 となる z はない。
    refine iff_of_false ?_ (by intro h; linarith [h.2])
    rintro ⟨z, hz, _⟩
    nlinarith [sq_nonneg ‖z‖]

namespace Alt.Coordinate

/-- z = x + yi とおくと，a²|z - 1|² - |(a - 2)z + a|² = a²{(x - 1)² + y²} - [{(a - 2)x + a}² +
(a - 2)²y²] = 4(a - 1)(x² + y² - ax)。 -/
theorem sq_sub_sq_eq_re_im (a : ℝ) (z : ℂ) :
    a ^ 2 * ‖z - 1‖ ^ 2 - ‖(a - 2) * z + a‖ ^ 2 =
      4 * (a - 1) * (z.re ^ 2 + z.im ^ 2 - a * z.re) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- z = x + yi とおくと，x² + y² = ax ⇔ (x - a/2)² + y² = (a/2)²，すなわち |z - a/2|² = (a/2)²。 -/
theorem sq_norm_sub_eq_re_im (a : ℝ) (z : ℂ) :
    ‖z - a / 2‖ ^ 2 - (a / 2) ^ 2 = z.re ^ 2 + z.im ^ 2 - a * z.re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- (1) 別解（座標）：a > 0，a ≠ 1 のとき，方程式を満たす z 全体の集合は，実軸上の 0 と a を
直径の両端とする円周（中心 a/2，半径 a/2）。 -/
theorem part1 (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) :
    solutions a = {z : ℂ | ‖z - a / 2‖ = a / 2} := by
  ext z
  have h4 : 4 * (a - 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.2 ha1)
  rw [mem_solutions_iff_sq ha, Set.mem_ofPred_eq, ← sub_eq_zero, sq_sub_sq_eq_re_im,
    mul_eq_zero, or_iff_right h4, ← sq_norm_sub_eq_re_im, sub_eq_zero,
    sq_eq_sq₀ (norm_nonneg _) (by positivity)]

/-- a ≠ 1 のとき，(1) より，2つの方程式をともに満たす z = x + yi があることは，
x² + y² = 6 - a，x² + y² = ax をともに満たす実数 x，y があることと同値。 -/
theorem exists_iff_exists_re_im {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    (∃ z : ℂ, ‖z‖ ^ 2 = 6 - a ∧ z ∈ solutions a) ↔
      ∃ x y : ℝ, x ^ 2 + y ^ 2 = 6 - a ∧ x ^ 2 + y ^ 2 = a * x := by
  rw [Alt.Coordinate.part1 a ha ha1]
  have hz (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hc (z : ℂ) : ‖z - a / 2‖ = a / 2 ↔ z.re ^ 2 + z.im ^ 2 = a * z.re := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← sub_eq_zero, sq_norm_sub_eq_re_im,
      sub_eq_zero]
  constructor
  · rintro ⟨z, h₁, h₂⟩
    exact ⟨z.re, z.im, hz z ▸ h₁, (hc z).1 h₂⟩
  · rintro ⟨x, y, h₁, h₂⟩
    refine ⟨⟨x, y⟩, ?_, (hc _).2 h₂⟩
    rw [hz]
    exact h₁

/-- a > 0 のとき，2式から ax = 6 - a，x = (6 - a)/a で，y² = 6 - a - x² となる実数 y がある
ことが条件。 -/
theorem exists_re_im_iff {a : ℝ} (ha : 0 < a) :
    (∃ x y : ℝ, x ^ 2 + y ^ 2 = 6 - a ∧ x ^ 2 + y ^ 2 = a * x) ↔
      0 ≤ 6 - a - ((6 - a) / a) ^ 2 := by
  constructor
  · rintro ⟨x, y, h₁, h₂⟩
    have hx : x = (6 - a) / a := by
      rw [eq_div_iff ha.ne']
      linarith
    rw [← hx]
    nlinarith [sq_nonneg y]
  · intro h
    refine ⟨(6 - a) / a, √(6 - a - ((6 - a) / a) ^ 2), ?_, ?_⟩
    · rw [Real.sq_sqrt h]
      ring
    · rw [Real.sq_sqrt h, mul_div_cancel₀ _ ha.ne']
      ring

/-- 6 - a - ((6 - a)/a)² = (6 - a)(a + 3)(a - 2)/a²。 -/
theorem sub_sq_div_eq {a : ℝ} (ha : 0 < a) :
    6 - a - ((6 - a) / a) ^ 2 = (6 - a) * (a + 3) * (a - 2) / a ^ 2 := by
  field_simp
  ring

/-- a > 0 のとき，(6 - a)(a + 3)(a - 2)/a² ≥ 0 ⇔ 2 ≤ a ≤ 6。 -/
theorem nonneg_iff {a : ℝ} (ha : 0 < a) :
    0 ≤ (6 - a) * (a + 3) * (a - 2) / a ^ 2 ↔ 2 ≤ a ∧ a ≤ 6 := by
  rw [le_div_iff₀ (by positivity), zero_mul]
  constructor
  · intro h
    have h' : 0 ≤ (6 - a) * (a - 2) := by
      have : 0 ≤ (a + 3) * ((6 - a) * (a - 2)) := by linarith [h]
      exact (mul_nonneg_iff_of_pos_left (by linarith)).1 this
    constructor <;> nlinarith
  · rintro ⟨h₁, h₂⟩
    have : 0 ≤ (6 - a) * (a + 3) := mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg this (by linarith)

/-- (2) 別解（座標）：a > 0 のとき，|z|² = 6 - a と a|z - 1| = |(a - 2)z + a| をともに満たす z が
存在するような a の範囲は a = 1 または 2 ≤ a ≤ 6。 -/
theorem part2 (a : ℝ) (ha : 0 < a) :
    (∃ z : ℂ, ‖z‖ ^ 2 = 6 - a ∧ z ∈ solutions a) ↔ a = 1 ∨ (2 ≤ a ∧ a ≤ 6) := by
  rcases eq_or_ne a 1 with rfl | ha1
  · -- a = 1 のとき，|z|² = 5 を満たす z（たとえば √5）が条件を満たす。
    simp only [solutions_one, Set.mem_univ, and_true, true_or, iff_true]
    refine ⟨(√5 : ℝ), ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [exists_iff_exists_re_im ha ha1, exists_re_im_iff ha, sub_sq_div_eq ha, nonneg_iff ha]
  simp only [ha1, false_or]

end Alt.Coordinate

end NyushiMath.Hokkaido.Y2025.Science.Problem04
