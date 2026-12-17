module

public import Mathlib

/-!
# 北海道大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.LateScience.Problem02

/-- 2¹⁰ = 1024 > 1000 = 10³。 -/
theorem ten_pow_three_lt_two_pow_ten : (10 : ℝ) ^ 3 < 2 ^ 10 := by
  norm_num

/-- 10³ < 2¹⁰ の両辺の常用対数をとって，3 < 10 log₁₀ 2。 -/
theorem three_lt_ten_mul_logb : (3 : ℝ) < 10 * Real.logb 10 2 := by
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (by norm_num)
    ten_pow_three_lt_two_pow_ten
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h

/-- (1) 0.3 < log₁₀ 2 が成り立つ。 -/
theorem part1 : (0.3 : ℝ) < Real.logb 10 2 := by
  have := three_lt_ten_mul_logb
  linarith

/-- 両辺に正の数 2³ を掛けて，(1100)² < 2⁻³ · 10ⁿ ⇔ 968 · 10⁴ < 10ⁿ。 -/
theorem lt_iff (n : ℕ) :
    (1100 : ℝ) ^ 2 < 2 ^ (-3 : ℤ) * 10 ^ n ↔ (968 * 10 ^ 4 : ℝ) < 10 ^ n := by
  rw [zpow_neg, zpow_ofNat, ← div_eq_inv_mul, lt_div_iff₀ (by norm_num)]
  constructor <;> intro h <;> linarith

/-- 10⁶ < 968 · 10⁴ < 10⁷。 -/
theorem ten_pow_six_lt_and_lt_ten_pow_seven :
    (10 : ℝ) ^ 6 < 968 * 10 ^ 4 ∧ (968 * 10 ^ 4 : ℝ) < 10 ^ 7 := by
  constructor <;> norm_num

/-- (2) (1100)² < 2⁻³ · 10ⁿ を満たす最小の自然数 n は 7。 -/
theorem part2 : IsLeast {n : ℕ | 0 < n ∧ (1100 : ℝ) ^ 2 < 2 ^ (-3 : ℤ) * 10 ^ n} 7 := by
  obtain ⟨h6, h7⟩ := ten_pow_six_lt_and_lt_ten_pow_seven
  refine ⟨⟨by norm_num, (lt_iff 7).2 h7⟩, fun n ⟨_, hn⟩ ↦ ?_⟩
  rw [lt_iff] at hn
  by_contra! h
  have : (10 : ℝ) ^ n ≤ 10 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- 2¹⁰ = 1024 < 1100 の両辺を2乗し，(2) の n = 7 の評価とあわせて 2²³ < 10⁷。 -/
theorem two_pow_23_lt : (2 : ℝ) ^ 23 < 10 ^ 7 := by
  have h1 : (2 : ℝ) ^ 20 < 1100 ^ 2 := by
    have : (2 : ℝ) ^ 10 < 1100 := by norm_num
    calc (2 : ℝ) ^ 20 = (2 ^ 10) ^ 2 := by ring
      _ < 1100 ^ 2 := by gcongr
  have h2 : (1100 : ℝ) ^ 2 < 2 ^ (-3 : ℤ) * 10 ^ 7 := part2.1.2
  rw [zpow_neg, zpow_ofNat] at h2
  have h3 : (2 : ℝ) ^ 20 < (2 ^ 3)⁻¹ * 10 ^ 7 := h1.trans h2
  calc (2 : ℝ) ^ 23 = 2 ^ 3 * 2 ^ 20 := by ring
    _ < 2 ^ 3 * ((2 ^ 3)⁻¹ * 10 ^ 7) := by gcongr
    _ = 10 ^ 7 := by rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

/-- 2²³ < 10⁷ の両辺の常用対数をとって，log₁₀ 2 < 7/23。 -/
theorem logb_lt_seven_div (h23 : (2 : ℝ) ^ 23 < 10 ^ 7) : Real.logb 10 2 < 7 / 23 := by
  have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (by norm_num) h23
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  rw [lt_div_iff₀ (by norm_num)]
  push_cast at h
  linarith

/-- 7/23 < 0.305 = 61/200（7 · 200 = 1400 < 1403 = 61 · 23）。 -/
theorem seven_div_lt : (7 / 23 : ℝ) < 0.305 := by
  norm_num

/-- (3) log₁₀ 2 < 0.305 が成り立つ。 -/
theorem part3 : Real.logb 10 2 < (0.305 : ℝ) :=
  (logb_lt_seven_div two_pow_23_lt).trans seven_div_lt

namespace Alt.Direct

/-- 2²³ = 8 · 1024² = 8388608 < 10⁷ を直接計算する。 -/
theorem two_pow_23_lt : (2 : ℝ) ^ 23 < 10 ^ 7 := by
  norm_num

/-- (3) 別解（2²³ の直接計算）：log₁₀ 2 < 0.305 が成り立つ。 -/
theorem part3 : Real.logb 10 2 < (0.305 : ℝ) :=
  (logb_lt_seven_div Alt.Direct.two_pow_23_lt).trans seven_div_lt

end Alt.Direct

end NyushiMath.Hokkaido.Y2026.LateScience.Problem02
