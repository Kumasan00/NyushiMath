module

public import Mathlib
import NyushiMath.Lib.Trigonometric

/-!
# 電気通信大学 2026年度入試 後期 情報理工学域 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateInfoEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateInfoEng.Problem02

open Complex ComplexConjugate

/-- 複素数 z = 4t + (t² - 4)i。 -/
noncomputable def z (t : ℝ) : ℂ := 4 * t + (t ^ 2 - 4) * I

/-- 複素数 w = 2z̄/(|z| - 2) - i。 -/
noncomputable def w (t : ℝ) : ℂ := 2 * conj (z t) / ((‖z t‖ - 2 : ℝ) : ℂ) - I

/-- w の実部 x。 -/
noncomputable def x (t : ℝ) : ℝ := (w t).re

/-- w の虚部 y。 -/
noncomputable def y (t : ℝ) : ℝ := (w t).im

/-- (v) の対象：t が実数全体を動くとき，複素数平面上で点 w が描く図形 C。 -/
noncomputable def C : Set ℂ := Set.range w

/-- (i) |z| = t² + 4 であり，|z| - 2 ≥ 2。 -/
theorem part1 (t : ℝ) : ‖z t‖ = t ^ 2 + 4 ∧ 2 ≤ ‖z t‖ - 2 := by
  have h : ‖z t‖ = t ^ 2 + 4 := by
    have hz : z t = ((4 * t : ℝ) : ℂ) + ((t ^ 2 - 4 : ℝ) : ℂ) * I := by
      unfold z
      push_cast
      ring
    rw [hz, Complex.norm_add_mul_I,
      show (4 * t) ^ 2 + (t ^ 2 - 4) ^ 2 = (t ^ 2 + 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  exact ⟨h, by rw [h]; linarith [sq_nonneg t]⟩

/-- (i) より |z| - 2 = t² + 2 だから，w = 2z̄/(t² + 2) - i の実部は 2(Re z)/(t² + 2)，
虚部は -2(Im z)/(t² + 2) - 1。 -/
theorem x_eq_and_y_eq (t : ℝ) :
    x t = 2 * (4 * t) / (t ^ 2 + 2) ∧ y t = -2 * (t ^ 2 - 4) / (t ^ 2 + 2) - 1 := by
  have h : ‖z t‖ - 2 = t ^ 2 + 2 := by rw [(part1 t).1]; ring
  have hre : (z t).re = 4 * t := by simp [z, ← ofReal_pow]
  have him : (z t).im = t ^ 2 - 4 := by simp [z, ← ofReal_pow]
  rw [x, y, w, h]
  constructor
  · rw [sub_re, div_ofReal_re, ← ofReal_ofNat, re_ofReal_mul, conj_re, hre, I_re, sub_zero]
  · rw [sub_im, div_ofReal_im, ← ofReal_ofNat, im_ofReal_mul, conj_im, him, I_im]
    ring

/-- (ii) x = 8t/(t² + 2)，y + 3 = 12/(t² + 2)。 -/
theorem part2 (t : ℝ) : x t = 8 * t / (t ^ 2 + 2) ∧ y t + 3 = 12 / (t ^ 2 + 2) := by
  have ht : t ^ 2 + 2 ≠ 0 := by positivity
  obtain ⟨hx, hy⟩ := x_eq_and_y_eq t
  refine ⟨by rw [hx]; ring, ?_⟩
  rw [hy]
  field_simp
  ring

/-- (iii) t = 3x/(2(y + 3))。 -/
theorem part3 (t : ℝ) : t = 3 * x t / (2 * (y t + 3)) := by
  have ht : t ^ 2 + 2 ≠ 0 := by positivity
  rw [(part2 t).1, (part2 t).2]
  field_simp
  ring

/-- 点 (a, b) が t の動くときの点 (x, y) の軌跡上にあるための条件（t の存在条件）：
a²/8 + b²/9 = 1 かつ b > -3。 -/
theorem exists_x_eq_and_y_eq_iff (a b : ℝ) :
    (∃ t, x t = a ∧ y t = b) ↔ a ^ 2 / 8 + b ^ 2 / 9 = 1 ∧ -3 < b := by
  constructor
  · rintro ⟨t, rfl, rfl⟩
    have hy : 0 < y t + 3 := by rw [(part2 t).2]; positivity
    -- (t² + 2)(y + 3) = 12 に t = 3x/(2(y + 3)) を代入する
    have h : (t ^ 2 + 2) * (y t + 3) = 12 := by
      rw [(part2 t).2]
      field_simp
    have h3 : t * (2 * (y t + 3)) = 3 * x t := (eq_div_iff (by positivity)).1 (part3 t)
    have h4 : 9 * x t ^ 2 + 8 * (y t + 3) ^ 2 = 48 * (y t + 3) := by
      linear_combination 4 * (y t + 3) * h - (t * (2 * (y t + 3)) + 3 * x t) * h3
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h, hb⟩
    have hb' : 0 < b + 3 := by linarith
    -- t = 3a/(2(b + 3)) とおくと t² + 2 = 12/(b + 3)
    have ht : (3 * a / (2 * (b + 3))) ^ 2 + 2 = 12 / (b + 3) := by
      field_simp
      linear_combination 72 * h
    refine ⟨3 * a / (2 * (b + 3)), ?_, ?_⟩
    · rw [(part2 _).1, ht]
      field_simp
      ring
    · refine add_right_cancel (b := 3) ?_
      rw [(part2 _).2, ht]
      field_simp

/-- (iv) t が実数全体を動くとき，点 (x, y) は楕円 E：x²/8 + y²/9 = 1 上を動く。 -/
theorem part4 (t : ℝ) : (x t, y t) ∈ {p : ℝ × ℝ | p.1 ^ 2 / 8 + p.2 ^ 2 / 9 = 1} :=
  ((exists_x_eq_and_y_eq_iff _ _).1 ⟨t, rfl, rfl⟩).1

/-- 楕円 a²/8 + b²/9 = 1 上の点 v = a + bi で，b > -3 となるのは v ≠ -3i のとき。 -/
theorem neg_three_lt_im_iff {v : ℂ} (h : v.re ^ 2 / 8 + v.im ^ 2 / 9 = 1) :
    -3 < v.im ↔ v ≠ -3 * I := by
  have hI : v = -3 * I ↔ v.re = 0 ∧ v.im = -3 := by simp [Complex.ext_iff]
  rw [ne_eq, hI]
  constructor
  · rintro hv ⟨-, him⟩
    linarith
  · intro hv
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg v.re]) fun him ↦ hv ⟨?_, him.symm⟩
    rw [← him] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- (v) 図形 C は，楕円 (Re w)²/8 + (Im w)²/9 = 1 から点 -3i を除いたもの。 -/
theorem part5 : C = {v : ℂ | v.re ^ 2 / 8 + v.im ^ 2 / 9 = 1} \ {-3 * I} := by
  ext v
  have hC : v ∈ C ↔ ∃ t, x t = v.re ∧ y t = v.im := by
    simp only [C, Set.mem_range, Complex.ext_iff, x, y]
  rw [hC, exists_x_eq_and_y_eq_iff]
  exact and_congr_right neg_three_lt_im_iff

/-! ### 別解 -/

namespace Alt.Substitution

/-- (iv) 別解（直接代入）：(ii) の式 x = 8t/(t² + 2)，y = 12/(t² + 2) - 3 を x²/8 + y²/9 に代入すると，
(8t² + (2 - t²)²)/(t² + 2)² = 1 となる。 -/
theorem part4 (t : ℝ) : (x t, y t) ∈ {p : ℝ × ℝ | p.1 ^ 2 / 8 + p.2 ^ 2 / 9 = 1} := by
  have ht : t ^ 2 + 2 ≠ 0 := by positivity
  rw [Set.mem_ofPred_eq, (part2 t).1, eq_sub_of_add_eq (part2 t).2]
  field_simp
  ring

end Alt.Substitution

namespace Alt.Trigonometric

/-- cos φ ≠ 0 のとき，t = √2 tan φ とおくと x = 2√2 sin 2φ，y = 3 cos 2φ。 -/
theorem x_eq_and_y_eq {φ : ℝ} (hφ : Real.cos φ ≠ 0) :
    x (√2 * Real.tan φ) = 2 * √2 * Real.sin (2 * φ) ∧
      y (√2 * Real.tan φ) = 3 * Real.cos (2 * φ) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- t² + 2 = 2(1 + tan² φ) = 2/cos² φ
  have ht : (√2 * Real.tan φ) ^ 2 + 2 = 2 / Real.cos φ ^ 2 := by
    rw [mul_pow, h2, Real.tan_eq_sin_div_cos]
    field_simp
    linarith [Real.sin_sq_add_cos_sq φ]
  constructor
  · rw [(part2 _).1, ht, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
    field_simp
    ring
  · rw [eq_sub_of_add_eq (part2 _).2, ht, Real.cos_two_mul]
    field_simp
    ring

/-- 任意の実数 t は，-π/2 < φ < π/2 を満たす φ を用いて t = √2 tan φ と表せる。 -/
theorem exists_eq_sqrt_two_mul_tan (t : ℝ) :
    ∃ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), t = √2 * Real.tan φ :=
  ⟨Real.arctan (t / √2), Real.arctan_mem_Ioo _, by rw [Real.tan_arctan]; field_simp⟩

/-- (iv) 別解（三角関数による媒介変数表示）：t = √2 tan φ とおくと x = 2√2 sin 2φ，y = 3 cos 2φ
だから，x²/8 + y²/9 = 1。 -/
theorem part4 (t : ℝ) : (x t, y t) ∈ {p : ℝ × ℝ | p.1 ^ 2 / 8 + p.2 ^ 2 / 9 = 1} := by
  obtain ⟨φ, hφ, rfl⟩ := exists_eq_sqrt_two_mul_tan t
  obtain ⟨hx, hy⟩ := x_eq_and_y_eq (Real.cos_pos_of_mem_Ioo hφ).ne'
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [Set.mem_ofPred_eq, hx, hy]
  linear_combination Real.sin (2 * φ) ^ 2 / 2 * h2 + Real.sin_sq_add_cos_sq (2 * φ)

/-- 楕円 a²/8 + b²/9 = 1 上の点は，-π ≦ θ < π を満たす θ を用いて (2√2 sin θ, 3 cos θ) と表せる。 -/
theorem exists_eq_sin_and_eq_cos {a b : ℝ} (h : a ^ 2 / 8 + b ^ 2 / 9 = 1) :
    ∃ θ ∈ Set.Ico (-Real.pi) Real.pi, a = 2 * √2 * Real.sin θ ∧ b = 3 * Real.cos θ := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨θ, hθ, hb, ha⟩ := NyushiMath.exists_cos_sin_Ico (x := b / 3) (y := a / (2 * √2))
    (by rw [div_pow, div_pow, mul_pow, h2]; linarith) (-Real.pi)
  refine ⟨θ, ⟨hθ.1, by linarith [hθ.2]⟩, ?_, ?_⟩
  · rw [← ha]
    field_simp
  · rw [← hb]
    field_simp

/-- (v) 別解（三角関数による媒介変数表示）：t = √2 tan φ（-π/2 < φ < π/2），θ = 2φ とおくと，
C は点 2√2 sin θ + 3i cos θ が -π < θ < π の範囲で描く図形であり，楕円から θ = -π に対応する
点 -3i を除いたものになる。 -/
theorem part5 : C = {v : ℂ | v.re ^ 2 / 8 + v.im ^ 2 / 9 = 1} \ {-3 * I} := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨part4 t, fun hv ↦ ?_⟩
    have hy : 0 < y t + 3 := by rw [(part2 t).2]; positivity
    have him : y t = -3 := by rw [y, hv]; simp
    linarith
  · rintro ⟨h, hv⟩
    obtain ⟨θ, ⟨h₁, h₂⟩, ha, hb⟩ := exists_eq_sin_and_eq_cos h
    have hθ : θ ≠ -Real.pi := by
      rintro rfl
      exact hv (Complex.ext (by simp [ha]) (by simp [hb]))
    have hφ : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [lt_of_le_of_ne h₁ hθ.symm], by linarith⟩
    obtain ⟨hx, hy⟩ := x_eq_and_y_eq (Real.cos_pos_of_mem_Ioo hφ).ne'
    rw [mul_div_cancel₀ θ two_ne_zero] at hx hy
    exact ⟨√2 * Real.tan (θ / 2), Complex.ext (hx.trans ha.symm) (hy.trans hb.symm)⟩

end Alt.Trigonometric

end NyushiMath.UEC.Y2026.LateInfoEng.Problem02
