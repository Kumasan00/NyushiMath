module

public import Mathlib

/-!
# 京都大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Science.Problem03

open Polynomial

/-- 整数係数の多項式 (x + 1)^(2^(n+1)) - (x² + 1)^(2^n)。 -/
noncomputable def poly (n : ℕ) : ℤ[X] := (X + 1) ^ 2 ^ (n + 1) - (X ^ 2 + 1) ^ 2 ^ n

/-- 条件：多項式のすべての係数が 2^m で割り切れる。 -/
def AllCoeffsDvd (n m : ℕ) : Prop := ∀ k, (2 : ℤ) ^ m ∣ (poly n).coeff k

/-- (x + 1)^(2^(n+1)) = (x² + 2x + 1)^(2^n)。 -/
theorem X_add_one_pow_eq (n : ℕ) :
    (X + 1 : ℤ[X]) ^ 2 ^ (n + 1) = (X ^ 2 + 2 * X + 1) ^ 2 ^ n := by
  rw [pow_succ', pow_mul]
  ring

/-- f = x² + 2x + 1，g = x² + 1 として，多項式は
(f - g)(f + g)(f² + g²)⋯(f^(2^(n-1)) + g^(2^(n-1))) と因数分解される。 -/
theorem poly_eq_prod (n : ℕ) :
    poly n = (∏ i ∈ Finset.range n, ((X ^ 2 + 2 * X + 1) ^ 2 ^ i + (X ^ 2 + 1) ^ 2 ^ i)) *
      ((X ^ 2 + 2 * X + 1) - (X ^ 2 + 1)) := by
  rw [poly, X_add_one_pow_eq, pow_two_pow_sub_pow_two_pow]

/-- f - g = 2x。 -/
theorem sub_eq_two_mul_X : ((X ^ 2 + 2 * X + 1) - (X ^ 2 + 1) : ℤ[X]) = 2 * X := by
  ring

/-- 自然数 l に対し，f^l + g^l はすべての係数が偶数である多項式である。 -/
theorem two_dvd_pow_add_pow (l : ℕ) :
    (2 : ℤ[X]) ∣ (X ^ 2 + 2 * X + 1) ^ l + (X ^ 2 + 1) ^ l := by
  have h₁ : (2 : ℤ[X]) ∣ (X ^ 2 + 2 * X + 1) ^ l - (X ^ 2 + 1) ^ l :=
    (sub_eq_two_mul_X ▸ dvd_mul_right 2 X).trans (sub_dvd_pow_sub_pow _ _ l)
  have h₂ : (X ^ 2 + 2 * X + 1 : ℤ[X]) ^ l + (X ^ 2 + 1) ^ l =
      ((X ^ 2 + 2 * X + 1) ^ l - (X ^ 2 + 1) ^ l) + 2 * (X ^ 2 + 1) ^ l := by
    ring
  rw [h₂]
  exact dvd_add h₁ (dvd_mul_right _ _)

/-- 多項式は 2^(n+1) で割り切れる。 -/
theorem two_pow_dvd_poly (n : ℕ) : (2 : ℤ[X]) ^ (n + 1) ∣ poly n := by
  rw [poly_eq_prod, sub_eq_two_mul_X, pow_succ]
  refine mul_dvd_mul ?_ (dvd_mul_right 2 X)
  have := Finset.prod_dvd_prod_of_dvd (s := Finset.range n) (fun _ ↦ (2 : ℤ[X])) _
    (fun i _ ↦ two_dvd_pow_add_pow (2 ^ i))
  rwa [Finset.prod_const, Finset.card_range] at this

/-- 多項式のすべての係数は 2^(n+1) で割り切れる。 -/
theorem allCoeffsDvd_succ (n : ℕ) : AllCoeffsDvd n (n + 1) := by
  have h := two_pow_dvd_poly n
  rw [show (2 : ℤ[X]) ^ (n + 1) = C ((2 : ℤ) ^ (n + 1)) by simp, C_dvd_iff_dvd_coeff] at h
  exact h

/-- 多項式の x の係数は 2^(n+1)C1 = 2^(n+1) である。 -/
theorem coeff_one_poly (n : ℕ) : (poly n).coeff 1 = 2 ^ (n + 1) := by
  have h : (X ^ 2 + 1 : ℤ[X]) ^ 2 ^ n = expand ℤ 2 ((X + 1) ^ 2 ^ n) := by
    simp [map_pow, map_add, expand_X]
  rw [poly, coeff_sub, h, coeff_expand two_pos, coeff_X_add_one_pow, Nat.choose_one_right]
  norm_num

/-- すべての係数が 2^m で割り切れるならば m ≤ n + 1 である。 -/
theorem le_of_allCoeffsDvd {n m : ℕ} (h : AllCoeffsDvd n m) : m ≤ n + 1 := by
  have h₁ := h 1
  rw [coeff_one_poly] at h₁
  have h₂ : (2 : ℕ) ^ m ∣ 2 ^ (n + 1) := by exact_mod_cast h₁
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h₂

/-- n が正の整数のとき，すべての係数が 2^m で割り切れるような正の整数 m の最大値は n + 1 である。 -/
theorem main (n : ℕ) (_hn : 0 < n) :
    IsGreatest {m : ℕ | 0 < m ∧ AllCoeffsDvd n m} (n + 1) :=
  ⟨⟨Nat.succ_pos n, allCoeffsDvd_succ n⟩, fun _ ⟨_, h⟩ ↦ le_of_allCoeffsDvd h⟩

end NyushiMath.Kyoto.Y2026.Science.Problem03
