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

namespace Alt.Binomial

/-- N = 2^n として，(x + 1)^(2N) = {(x² + 1) + 2x}^N を二項定理で展開すると，
j = 0 の項が (x² + 1)^N と打ち消し合い，多項式は
Σ_{j=1}^{N} NCj (2x)^j (x² + 1)^(N - j) となる（和の添字は j + 1 でとる）。 -/
theorem poly_eq_sum (n : ℕ) :
    poly n = ∑ j ∈ Finset.range (2 ^ n),
      (2 * X) ^ (j + 1) * (X ^ 2 + 1) ^ (2 ^ n - (j + 1)) * ((2 ^ n).choose (j + 1) : ℤ[X]) := by
  have h : (X + 1 : ℤ[X]) ^ 2 ^ (n + 1) = (2 * X + (X ^ 2 + 1)) ^ 2 ^ n := by
    rw [X_add_one_pow_eq]
    ring
  rw [poly, h, add_pow, Finset.sum_range_succ']
  simp

/-- 1 ≤ j ≤ N のとき j·NCj = N·(N-1)C(j-1) より，j·NCj は N = 2^n で割り切れる
（j を j + 1 として書く）。 -/
theorem two_pow_dvd_mul_choose (n j : ℕ) : 2 ^ n ∣ (j + 1) * (2 ^ n).choose (j + 1) := by
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero n two_ne_zero)
  rw [hM]
  refine ⟨M.choose j, ?_⟩
  rw [mul_comm (j + 1), ← Nat.add_one_mul_choose_eq]

/-- 1 ≤ j ≤ N のとき，NCj·2^j は 2^(n+1) で割り切れる（j を j + 1 として書く）。
j = 2^v·q（q は奇数）とすると，v + 1 ≤ 2^v ≤ j であり，
j·NCj·2^j は 2^(n+j) で割り切れるから，q·NCj·2^j は 2^(n+1) で割り切れる。 -/
theorem two_pow_dvd_choose_mul_two_pow (n j : ℕ) :
    2 ^ (n + 1) ∣ (2 ^ n).choose (j + 1) * 2 ^ (j + 1) := by
  set k := j + 1 with hk
  set c := (2 ^ n).choose k
  obtain ⟨v, q, hq, hkq⟩ := Nat.exists_eq_two_pow_mul_odd (n := k) (by omega)
  -- v + 1 ≤ 2^v ≤ k
  have hv : v + 1 ≤ k := by
    have h₁ : v < 2 ^ v := Nat.lt_two_pow_self
    have h₂ : 2 ^ v ≤ k := Nat.le_of_dvd (by omega) ⟨q, hkq⟩
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hv
  -- k·c·2^k は 2^(n+k) で割り切れる
  have h₁ : 2 ^ (n + k) ∣ k * c * 2 ^ k := by
    rw [pow_add]
    exact mul_dvd_mul (two_pow_dvd_mul_choose n j) dvd_rfl
  -- 両辺を 2^v で割る
  have h₂ : 2 ^ (n + 1 + r) ∣ q * (c * 2 ^ k) := by
    have h₃ : 2 ^ v * 2 ^ (n + 1 + r) ∣ 2 ^ v * (q * (c * 2 ^ k)) := by
      have e₁ : 2 ^ (n + k) = 2 ^ v * 2 ^ (n + 1 + r) := by
        rw [← pow_add]
        congr 1
        omega
      have e₂ : k * c * 2 ^ k = 2 ^ v * (q * (c * 2 ^ k)) := by
        rw [hkq]
        ring
      rwa [e₁, e₂] at h₁
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos two_pos v) h₃
  have h₄ : 2 ^ (n + 1) ∣ q * (c * 2 ^ k) :=
    (pow_dvd_pow 2 (Nat.le_add_right (n + 1) r)).trans h₂
  -- q は奇数なので 2^(n+1) と互いに素
  have h₅ : Nat.Coprime (2 ^ (n + 1)) q :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 hq)
  exact h₅.dvd_of_dvd_mul_left h₄

/-- 多項式は 2^(n+1) で割り切れる。 -/
theorem two_pow_dvd_poly (n : ℕ) : (C ((2 : ℤ) ^ (n + 1))) ∣ poly n := by
  rw [poly_eq_sum]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have e : (2 * X : ℤ[X]) ^ (j + 1) * (X ^ 2 + 1) ^ (2 ^ n - (j + 1)) *
      ((2 ^ n).choose (j + 1) : ℤ[X]) =
      C (((2 ^ n).choose (j + 1) * 2 ^ (j + 1) : ℕ) : ℤ) *
        (X ^ (j + 1) * (X ^ 2 + 1) ^ (2 ^ n - (j + 1))) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow, map_natCast,
      C_ofNat]
    ring
  rw [e]
  refine dvd_mul_of_dvd_left (C_dvd_iff_dvd_coeff _ _ |>.2 fun i ↦ ?_) _
  rw [coeff_C]
  split_ifs
  · exact_mod_cast two_pow_dvd_choose_mul_two_pow n j
  · exact dvd_zero _

/-- 多項式のすべての係数は 2^(n+1) で割り切れる。 -/
theorem allCoeffsDvd_succ (n : ℕ) : AllCoeffsDvd n (n + 1) :=
  (C_dvd_iff_dvd_coeff _ _).1 (two_pow_dvd_poly n)

/-- 別解（二項定理）：n が正の整数のとき，すべての係数が 2^m で割り切れるような
正の整数 m の最大値は n + 1 である。 -/
theorem main (n : ℕ) (_hn : 0 < n) :
    IsGreatest {m : ℕ | 0 < m ∧ AllCoeffsDvd n m} (n + 1) :=
  ⟨⟨Nat.succ_pos n, allCoeffsDvd_succ n⟩, fun _ ⟨_, h⟩ ↦ le_of_allCoeffsDvd h⟩

end Alt.Binomial

end NyushiMath.Kyoto.Y2026.Science.Problem03
