module

public import Mathlib
import NyushiMath.Lib.Vieta

/-!
# 大阪医科薬科大学 2025年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.LateMedicine.Problem02

open Complex
open scoped Real ComplexConjugate

/-- 複素数 z = cos(2π/7) + i sin(2π/7)。 -/
noncomputable def z : ℂ := Real.cos (2 / 7 * π) + I * Real.sin (2 / 7 * π)

/-- ド・モアブルの定理：zⁿ = cos(n・2π/7) + i sin(n・2π/7)。 -/
theorem z_pow (n : ℕ) :
    z ^ n = Real.cos (n * (2 / 7 * π)) + I * Real.sin (n * (2 / 7 * π)) := by
  have h := cos_add_sin_mul_I_pow n ((2 / 7 * π : ℝ) : ℂ)
  rw [z, mul_comm I, mul_comm I, ofReal_cos, ofReal_sin, h]
  push_cast
  rfl

/-- z⁷ = 1（7・2π/7 = 2π）。 -/
theorem z_pow_seven : z ^ 7 = 1 := by
  rw [z_pow, show ((7 : ℕ) : ℝ) * (2 / 7 * π) = 2 * π by push_cast; ring, Real.cos_two_pi,
    Real.sin_two_pi]
  simp

/-- z ≠ 1（虚部 sin(2π/7) が正）。 -/
theorem z_ne_one : z ≠ 1 := by
  intro h
  have him : Real.sin (2 / 7 * π) = 0 := by
    simpa [z, -ofReal_cos, -ofReal_sin] using congrArg Complex.im h
  have := Real.sin_pos_of_pos_of_lt_pi (x := 2 / 7 * π) (by positivity)
    (by linarith [Real.pi_pos])
  exact this.ne' him

/-- z⁶ + z⁵ + z⁴ + z³ + z² + z = -1（z⁷ - 1 = (z - 1)(z⁶ + ⋯ + z + 1) = 0 と z ≠ 1 から）。 -/
theorem z_sum : z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z = -1 := by
  have h : (z - 1) * (z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1) = 0 := by
    linear_combination z_pow_seven
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 z_ne_one))

/-- z と共役複素数の積は 1（|z|² = cos² + sin² = 1）。 -/
theorem z_mul_conj : z * conj z = 1 := by
  rw [mul_conj, normSq_apply]
  norm_cast
  simp only [z, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  linear_combination Real.cos_sq_add_sin_sq (2 / 7 * π)

/-- z の共役複素数は z⁶（z⁷ = 1 と z・z̄ = 1 から）。 -/
theorem conj_z : conj z = z ^ 6 := by
  linear_combination z ^ 6 * z_mul_conj - conj z * z_pow_seven

/-- z² の共役複素数は z⁵。 -/
theorem conj_z_sq : conj (z ^ 2) = z ^ 5 := by
  rw [map_pow, conj_z]
  linear_combination z ^ 5 * z_pow_seven

/-- z³ の共役複素数は z⁴。 -/
theorem conj_z_cube : conj (z ^ 3) = z ^ 4 := by
  rw [map_pow, conj_z]
  linear_combination (z ^ 11 + z ^ 4) * z_pow_seven

/-- (1) z⁵⁶⁷ + 1/z⁵⁶⁷ の値は 2 である。 -/
theorem part1 : z ^ 567 + 1 / z ^ 567 = 2 := by
  have h : z ^ 567 = 1 := by
    rw [show 567 = 7 * 81 by norm_num, pow_mul, z_pow_seven, one_pow]
  rw [h]
  norm_num

/-- (2) (z + z² + z⁴)(z³ + z⁵ + z⁶) の値は 2 である。 -/
theorem part2 : (z + z ^ 2 + z ^ 4) * (z ^ 3 + z ^ 5 + z ^ 6) = 2 := by
  linear_combination z_sum + (z ^ 3 + z ^ 2 + z + 3) * z_pow_seven

/-- (3) z + z² + z³ の実部の値は -1/2 である。 -/
theorem part3 : (z + z ^ 2 + z ^ 3).re = -1 / 2 := by
  -- w + w̄ = 2 Re(w) を w = z + z² + z³ に使う
  have h := add_conj (z + z ^ 2 + z ^ 3)
  rw [map_add, map_add, conj_z, conj_z_sq, conj_z_cube] at h
  have h' : (((2 * (z + z ^ 2 + z ^ 3).re : ℝ)) : ℂ) = ((-1 : ℝ) : ℂ) := by
    push_cast at h ⊢
    linear_combination z_sum - h
  linarith [ofReal_injective h']

/-! ### (3) の別解：(2) の 2 数を解とする 2 次方程式 -/

namespace Alt.Quadratic

/-- α = z + z² + z⁴ は t² + t + 2 = 0 の解（β = z³ + z⁵ + z⁶ とおくと α + β = -1，αβ = 2）。 -/
theorem quadratic_eq_zero : (z + z ^ 2 + z ^ 4) ^ 2 + (z + z ^ 2 + z ^ 4) + 2 = 0 := by
  linear_combination (z + z ^ 2 + z ^ 4) * z_sum - part2

/-- t² + t + 2 = 0 の解は t = (-1 ± √7 i)/2。 -/
theorem eq_or_eq_of_quadratic {t : ℂ} (ht : t ^ 2 + t + 2 = 0) :
    t = (-1 + √7 * I) / 2 ∨ t = (-1 - √7 * I) / 2 := by
  have h7 : ((√7 : ℝ) : ℂ) ^ 2 = 7 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have h : (t - (-1 + √7 * I) / 2) * (t - (-1 - √7 * I) / 2) = 0 := by
    linear_combination ht - (√7 : ℂ) ^ 2 / 4 * I_sq + h7 / 4
  exact (mul_eq_zero.1 h).imp sub_eq_zero.1 sub_eq_zero.1

/-- (3) 別解（解と係数の関係）：z + z² + z⁴ は t² + t + 2 = 0 の解 (-1 ± √7 i)/2 で，実部は -1/2。
z⁴ と z³ は共役で実部が等しいから，z + z² + z³ の実部も -1/2 である。 -/
theorem part3 : (z + z ^ 2 + z ^ 3).re = -1 / 2 := by
  have h43 : (z ^ 4).re = (z ^ 3).re := by rw [← conj_z_cube, conj_re]
  have h : (z + z ^ 2 + z ^ 4).re = -1 / 2 := by
    rcases eq_or_eq_of_quadratic quadratic_eq_zero with h | h <;> rw [h] <;> simp
  rw [add_re, h43] at h
  rwa [add_re]

end Alt.Quadratic

/-! ### (3) の三角関数による別解 -/

/-- z + z² + z³ の実部は cos(2π/7) + cos(4π/7) + cos(6π/7)（三角関数による別解で共通に使う）。 -/
theorem Alt.re_eq_cos_add_cos_add_cos : (z + z ^ 2 + z ^ 3).re =
    Real.cos (2 * (π / 7)) + Real.cos (4 * (π / 7)) + Real.cos (6 * (π / 7)) := by
  have h (n : ℕ) : (z ^ n).re = Real.cos (n * (2 / 7 * π)) := by
    simp [z_pow, -ofReal_cos, -ofReal_sin]
  have h1 := h 1
  rw [pow_one] at h1
  rw [add_re, add_re, h1, h, h]
  push_cast
  ring_nf

namespace Alt.ProductToSum

/-- 積和の公式で和を階差にする：
2 sin θ (cos 2θ + cos 4θ + cos 6θ) = sin 7θ - sin θ。 -/
theorem two_mul_sin_mul_sum (θ : ℝ) :
    2 * Real.sin θ * (Real.cos (2 * θ) + Real.cos (4 * θ) + Real.cos (6 * θ)) =
      Real.sin (7 * θ) - Real.sin θ := by
  have h (k : ℝ) : 2 * Real.sin θ * Real.cos (k * θ) =
      Real.sin ((k + 1) * θ) - Real.sin ((k - 1) * θ) := by
    rw [add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
    ring
  rw [mul_add, mul_add, h, h, h]
  norm_num

/-- (3) 別解（積和の公式）：実部 cos(2π/7) + cos(4π/7) + cos(6π/7) に 2 sin(π/7) をかけると
sin π - sin(π/7) = -sin(π/7) となるから，実部は -1/2 である。 -/
theorem part3 : (z + z ^ 2 + z ^ 3).re = -1 / 2 := by
  rw [Alt.re_eq_cos_add_cos_add_cos]
  have hs : Real.sin (π / 7) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have h := two_mul_sin_mul_sum (π / 7)
  rw [show 7 * (π / 7) = π by ring, Real.sin_pi] at h
  apply mul_left_cancel₀ hs
  linarith

end Alt.ProductToSum

namespace Alt.Cubic

/-- cos 4θ = cos 3θ，cos θ ≠ 1 ならば，c = cos θ は 8c³ + 4c² - 4c - 1 = 0 を満たす
（倍角・3倍角の公式から (c - 1)(8c³ + 4c² - 4c - 1) = 0）。 -/
theorem cubic_eq_zero {θ : ℝ} (h : Real.cos (4 * θ) = Real.cos (3 * θ)) (h1 : Real.cos θ ≠ 1) :
    8 * Real.cos θ ^ 3 + 4 * Real.cos θ ^ 2 - 4 * Real.cos θ - 1 = 0 := by
  rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul,
    Real.cos_three_mul] at h
  refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 h1)
  linear_combination h

/-- (3) 別解（3次方程式の解と係数の関係）：θ = 2π/7，4π/7，6π/7 は 7θ が 2π の整数倍で
cos 4θ = cos 3θ を満たすから，cos θ は 8c³ + 4c² - 4c - 1 = 0 の異なる3つの解で，
その和である実部は -1/2 である。 -/
theorem part3 : (z + z ^ 2 + z ^ 3).re = -1 / 2 := by
  have hπ := Real.pi_pos
  rw [Alt.re_eq_cos_add_cos_add_cos]
  -- cos は 0 ≦ θ ≦ π で減少するから，1 > cos(2π/7) > cos(4π/7) > cos(6π/7)
  have h₁ : Real.cos (2 * (π / 7)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have h₂ : Real.cos (4 * (π / 7)) < Real.cos (2 * (π / 7)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h₃ : Real.cos (6 * (π / 7)) < Real.cos (4 * (π / 7)) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  -- 4θ = 2kπ - 3θ（θ = 2kπ/7）
  have h (k : ℕ) : Real.cos (4 * (2 * k * (π / 7))) = Real.cos (3 * (2 * k * (π / 7))) := by
    rw [show 4 * (2 * k * (π / 7)) = k * (2 * π) - 3 * (2 * k * (π / 7)) by ring,
      Real.cos_nat_mul_two_pi_sub]
  have e₁ := h 1
  have e₂ := h 2
  have e₃ := h 3
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at e₁ e₂ e₃
  -- 解と係数の関係
  have hv := (NyushiMath.vieta_cubic (a := (8 : ℝ)) (b := 4) (c := -4) (d := -1) (by norm_num)
    h₂.ne' h₃.ne' (h₃.trans h₂).ne
    (by linear_combination cubic_eq_zero e₁ h₁.ne)
    (by linear_combination cubic_eq_zero e₂ (h₂.trans h₁).ne)
    (by linear_combination cubic_eq_zero e₃ (h₃.trans (h₂.trans h₁)).ne)).1
  linarith

end Alt.Cubic

end NyushiMath.OMPU.Y2025.LateMedicine.Problem02
