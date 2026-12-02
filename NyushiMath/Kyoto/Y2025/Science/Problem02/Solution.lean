module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem02

/-- 正の整数 x, y, z を用いて N = 9z² = x⁶ + y⁴ と表される正の整数 N 全体。 -/
def numbers : Set ℕ :=
  {N | 0 < N ∧ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ N = 9 * z ^ 2 ∧ 9 * z ^ 2 = x ^ 6 + y ^ 4}

/-- 平方数を 3 で割った余りは 0 か 1 なので，x⁶ + y⁴ が 3 の倍数ならば x, y はともに 3 の倍数。 -/
theorem three_dvd_of_three_dvd_add {x y : ℕ} (h : 3 ∣ x ^ 6 + y ^ 4) : 3 ∣ x ∧ 3 ∣ y := by
  have hx : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hy : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, Nat.pow_mod y] at h
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  interval_cases x % 3 <;> interval_cases y % 3 <;> simp_all

/-- x = 3X，y = 3Y のとき，9z² = x⁶ + y⁴ は z² = 3²(3²X⁶ + Y⁴) となるので z も 3 の倍数。 -/
theorem three_dvd_of_eq {X Y z : ℕ} (h : 9 * z ^ 2 = (3 * X) ^ 6 + (3 * Y) ^ 4) : 3 ∣ z := by
  have h' : z ^ 2 = 3 ^ 2 * (3 ^ 2 * X ^ 6 + Y ^ 4) := by linarith [h]
  have : 3 ∣ z ^ 2 := ⟨3 * (3 ^ 2 * X ^ 6 + Y ^ 4), by rw [h']; ring⟩
  exact Nat.prime_three.dvd_of_dvd_pow this

/-- x = 3X，y = 3Y，z = 3Z のとき，9z² = x⁶ + y⁴ は (Z - Y²)(Z + Y²) = 9X⁶ と同値。 -/
theorem sub_mul_add_eq {X Y Z : ℕ} :
    9 * (3 * Z) ^ 2 = (3 * X) ^ 6 + (3 * Y) ^ 4 ↔
      ((Z : ℤ) - Y ^ 2) * (Z + Y ^ 2) = 9 * X ^ 6 := by
  constructor
  · intro h
    have h' : ((9 * (3 * Z) ^ 2 : ℕ) : ℤ) = (((3 * X) ^ 6 + (3 * Y) ^ 4 : ℕ) : ℤ) := by rw [h]
    push_cast at h'
    linarith
  · intro h
    have h' : ((9 * (3 * Z) ^ 2 : ℕ) : ℤ) = (((3 * X) ^ 6 + (3 * Y) ^ 4 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h'

/-- X = 1 のとき，(Z - Y²)(Z + Y²) = 9 を満たす自然数（Y > 0）は Z - Y² = 1，Z + Y² = 9 より
Y = 2，Z = 5 のみ。 -/
theorem eq_of_sub_mul_add_eq_nine {Y Z : ℕ} (hY : 0 < Y)
    (h : ((Z : ℤ) - Y ^ 2) * (Z + Y ^ 2) = 9) : Y = 2 ∧ Z = 5 := by
  have hpos : (0 : ℤ) < Z + Y ^ 2 := by
    rcases Nat.eq_zero_or_pos Z with rfl | hZ
    · nlinarith [sq_nonneg ((Y : ℤ) ^ 2)]
    · positivity
  have hdvd : (Z : ℤ) + Y ^ 2 ∣ 9 := ⟨(Z : ℤ) - Y ^ 2, by rw [← h]; ring⟩
  have hle : (Z : ℤ) + Y ^ 2 ≤ 9 := Int.le_of_dvd (by norm_num) hdvd
  have hZ : Z ≤ 9 := by
    have : (0 : ℤ) ≤ (Y : ℤ) ^ 2 := by positivity
    omega
  have hY' : Y ≤ 3 := by nlinarith
  interval_cases Y <;> interval_cases Z <;> simp_all

/-- X ≥ 2 のとき，N = (3X)⁶ + (3Y)⁴ ≥ 6⁶ = 46656。 -/
theorem le_of_two_le {X Y : ℕ} (hX : 2 ≤ X) : 46656 ≤ (3 * X) ^ 6 + (3 * Y) ^ 4 := by
  have : 6 ^ 6 ≤ (3 * X) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  norm_num at this
  omega

/-- (x, y, z) = (3, 6, 15) のとき N = 9 · 15² = 3⁶ + 6⁴ = 2025。 -/
theorem mem_numbers : 2025 ∈ numbers :=
  ⟨by norm_num, 3, 6, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- N の最小値は 2025 である。 -/
theorem main : IsLeast numbers 2025 := by
  refine ⟨mem_numbers, ?_⟩
  rintro N ⟨-, x, y, z, hx, hy, hz, rfl, h⟩
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := three_dvd_of_three_dvd_add (x := x) (y := y)
    ⟨3 * z ^ 2, by rw [← h]; ring⟩
  obtain ⟨Z, rfl⟩ := three_dvd_of_eq h
  rcases Nat.lt_or_ge X 2 with hX | hX
  · obtain rfl : X = 1 := by omega
    obtain ⟨rfl, rfl⟩ := eq_of_sub_mul_add_eq_nine (Y := Y) (Z := Z) (by omega)
      (by simpa using sub_mul_add_eq.1 h)
    norm_num
  · rw [h]
    linarith [le_of_two_le (Y := Y) hX]

end NyushiMath.Kyoto.Y2025.Science.Problem02
