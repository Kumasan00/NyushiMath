module

public import Mathlib

/-!
# 京都大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem01

/-- 2025 = 3⁴·5² より log 2025 = 4 log 3 + 2 log 5。 -/
theorem log_2025 : Real.log 2025 = 4 * Real.log 3 + 2 * Real.log 5 := by
  rw [show (2025 : ℝ) = 3 ^ 4 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- a > 0，b > 0 のとき，a^s = b^t の両辺の対数をとると s log a = t log b。 -/
theorem mul_log_eq_of_rpow_eq {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ^ s = b ^ t) :
    s * Real.log a = t * Real.log b := by
  rw [← Real.log_rpow ha, ← Real.log_rpow hb, h]

/-- 問1 実数 x, y, z が 2025^x = 3^y = 5^z を満たすならば，2xy + 4xz - yz = 0。 -/
theorem part1 (x y z : ℝ) (h₁ : (2025 : ℝ) ^ x = 3 ^ y) (h₂ : (3 : ℝ) ^ y = 5 ^ z) :
    2 * x * y + 4 * x * z - y * z = 0 := by
  have e₁ := mul_log_eq_of_rpow_eq (by norm_num) (by norm_num) h₁
  have e₂ := mul_log_eq_of_rpow_eq (by norm_num) (by norm_num) h₂
  rw [log_2025] at e₁
  have ha : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log 5 := Real.log_pos (by norm_num)
  -- 両辺に log 3 · log 5 を掛けると，x(4 log 3 + 2 log 5) = y log 3 = z log 5 から従う
  have : (2 * x * y + 4 * x * z - y * z) * (Real.log 3 * Real.log 5) = 0 := by
    linear_combination (y * Real.log 3) * e₁ - (4 * x * Real.log 3 - y * Real.log 3) * e₂
  exact (mul_eq_zero.1 this).resolve_right (mul_pos ha hb).ne'

/-- n⁴ + 6n² + 23 を n² + n + 3 で割ると，商は n² - n + 4，余りは 11 - n。 -/
theorem quartic_eq (n : ℤ) :
    n ^ 4 + 6 * n ^ 2 + 23 = (n ^ 2 + n + 3) * (n ^ 2 - n + 4) + (11 - n) := by
  ring

/-- n⁴ + 6n² + 23 が n² + n + 3 で割り切れることは，11 - n が n² + n + 3 で割り切れることと同値。 -/
theorem dvd_quartic_iff (n : ℤ) :
    n ^ 2 + n + 3 ∣ n ^ 4 + 6 * n ^ 2 + 23 ↔ n ^ 2 + n + 3 ∣ 11 - n := by
  rw [quartic_eq, dvd_add_right (dvd_mul_right _ _)]

/-- 正の整数 n について，11 - n が n² + n + 3 で割り切れるのは，11 - n = 0 のときか
|11 - n| ≥ n² + n + 3 のときで，n = 1, 2, 11 に限る。 -/
theorem eq_of_dvd {n : ℤ} (hn : 0 < n) (h : n ^ 2 + n + 3 ∣ 11 - n) :
    n = 1 ∨ n = 2 ∨ n = 11 := by
  rcases eq_or_ne (11 - n) 0 with h0 | h0
  · right; right; linarith
  · have hle : n ^ 2 + n + 3 ≤ |11 - n| := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 h)
    have : n ≤ 2 := by
      rcases abs_cases (11 - n) with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] at hle <;> nlinarith
    omega

/-- 問2 n⁴ + 6n² + 23 が n² + n + 3 で割り切れる正の整数 n は 1, 2, 11 である。 -/
theorem part2 (n : ℕ) :
    (0 < n ∧ n ^ 2 + n + 3 ∣ n ^ 4 + 6 * n ^ 2 + 23) ↔ n ∈ ({1, 2, 11} : Set ℕ) := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  rw [dvd_quartic_iff]
  constructor
  · rintro ⟨hn, h⟩
    rcases eq_of_dvd (by exact_mod_cast hn) h with h | h | h <;> simp <;> omega
  · rintro (rfl | rfl | rfl) <;> norm_num

namespace Alt.Divisor

/-- (11 - n)(n + 12) = 135 - (n² + n + 3)。 -/
theorem factor_eq (n : ℤ) : (11 - n) * (n + 12) = 135 - (n ^ 2 + n + 3) := by
  ring

/-- 11 - n が n² + n + 3 で割り切れるならば，135 = (11 - n)(n + 12) + (n² + n + 3) より
n² + n + 3 は 135 の約数。 -/
theorem dvd_135 {n : ℤ} (h : n ^ 2 + n + 3 ∣ 11 - n) : n ^ 2 + n + 3 ∣ 135 := by
  have e : (135 : ℤ) = (11 - n) * (n + 12) + (n ^ 2 + n + 3) := by rw [factor_eq]; ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left h _) dvd_rfl

/-- 135 = 3³·5 より，135 の正の約数は 3³ の約数 1, 3, 9, 27 と 5 の約数 1, 5 の積で，
1, 3, 5, 9, 15, 27, 45, 135。 -/
theorem divisors_135 : Nat.divisors 135 = {1, 3, 5, 9, 15, 27, 45, 135} := by
  rw [show (135 : ℕ) = 3 ^ 3 * 5 by norm_num, Nat.divisors_mul,
    Nat.divisors_prime_pow (by norm_num), Nat.Prime.divisors (by norm_num)]
  -- {1, 3, 9, 27} と {1, 5} の積の 8 通りを計算する
  decide

/-- 正の整数 n について，n² + n + 3 が 135 の約数ならば，n² + n + 3 ≥ 5 から
n² + n + 3 は 5, 9, 15, 27, 45, 135 のいずれかで，n = 1, 2, 3, 6, 11。 -/
theorem eq_of_dvd_135 {n : ℕ} (hn : 0 < n) (h : n ^ 2 + n + 3 ∣ 135) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 ∨ n = 11 := by
  have hmem : n ^ 2 + n + 3 ∈ Nat.divisors 135 := Nat.mem_divisors.2 ⟨h, by norm_num⟩
  rw [divisors_135] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  -- n ≥ 1 より n² + n + 3 ≥ 5 なので，1，3 にはならない
  · nlinarith
  · nlinarith
  -- n² + n + 3 = 5, 9, 15 のとき n = 1, 2, 3
  · left; nlinarith
  · right; left; nlinarith
  · right; right; left; nlinarith
  -- 4² + 4 + 3 = 23 < 27 < 33 = 5² + 5 + 3 なので，27 にはならない
  · rcases le_or_gt n 4 with h' | h' <;> nlinarith
  -- n² + n + 3 = 45, 135 のとき n = 6, 11
  · right; right; right; left; nlinarith
  · right; right; right; right; nlinarith

/-- 問2 別解（約数）：n⁴ + 6n² + 23 が n² + n + 3 で割り切れる正の整数 n は 1, 2, 11 である。 -/
theorem part2 (n : ℕ) :
    (0 < n ∧ n ^ 2 + n + 3 ∣ n ^ 4 + 6 * n ^ 2 + 23) ↔ n ∈ ({1, 2, 11} : Set ℕ) := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  rw [dvd_quartic_iff]
  constructor
  · rintro ⟨hn, h⟩
    have h135 : n ^ 2 + n + 3 ∣ 135 := by exact_mod_cast dvd_135 h
    rcases eq_of_dvd_135 hn h135 with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    -- n = 3 のとき 15 ∤ 8，n = 6 のとき 45 ∤ 5 で不適
    · norm_num at h
    · norm_num at h
    · simp
  · rintro (rfl | rfl | rfl) <;> norm_num

end Alt.Divisor

end NyushiMath.Kyoto.Y2025.Humanities.Problem01
