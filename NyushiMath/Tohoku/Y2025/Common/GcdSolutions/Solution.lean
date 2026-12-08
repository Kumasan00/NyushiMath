module

public import Mathlib

/-!
# 最大公約数と不定方程式の整数解（東北大学 2025年度入試 後期 理系・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Common/GcdSolutions/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Common.GcdSolutions

/-- a = 31243。 -/
def a : ℤ := 31243

/-- b = 17711。 -/
def b : ℤ := 17711

/-- a と b の最大公約数 d。 -/
def d : ℕ := Int.gcd a b

/-- (2) の組全体：ax + by = d と |2x + y| ≤ 400 を同時に満たす整数の組 (x, y)。 -/
def solutions : Set (ℤ × ℤ) :=
  {p | a * p.1 + b * p.2 = d ∧ |2 * p.1 + p.2| ≤ 400}

/-- a = 199 × 157。 -/
theorem a_eq : a = 199 * 157 := by norm_num [a]

/-- b = 199 × 89。 -/
theorem b_eq : b = 199 * 89 := by norm_num [b]

/-- 互除法の1段目：a = 2b - 4179。 -/
theorem a_eq_two_mul_b_sub : a = 2 * b - 4179 := by norm_num [a, b]

/-- 互除法の2段目：b = 4179 × 4 + 995。 -/
theorem b_eq_mul_add : b = 4179 * 4 + 995 := by norm_num [b]

/-- 互除法の3段目：4179 = 995 × 4 + 199。 -/
theorem eq_4179 : (4179 : ℤ) = 995 * 4 + 199 := by norm_num

/-- 互除法の列（a = 2b - 4179，b = 4179 × 4 + 995，4179 = 995 × 4 + 199）を逆にたどると，
199 = 4179 - 995 × 4 = 4179 - (b - 4179 × 4) × 4 = 17 × 4179 - 4b = 17(2b - a) - 4b より
a × (-17) + b × 30 = 199。 -/
theorem bezout : a * (-17) + b * 30 = 199 := by
  symm
  calc (199 : ℤ) = 4179 - 995 * 4 := by rw [eq_4179]; ring
    _ = 4179 - (b - 4179 * 4) * 4 := by rw [b_eq_mul_add]; ring
    _ = 17 * 4179 - 4 * b := by ring
    _ = 17 * (2 * b - a) - 4 * b := by rw [a_eq_two_mul_b_sub]; ring
    _ = a * (-17) + b * 30 := by ring

/-- (1) a と b の最大公約数は d = 199。 -/
theorem part1 : d = 199 := by
  -- ユークリッドの互除法：gcd(a, b) = gcd(b, 4179) = gcd(4179, 995) = gcd(995, 199) = 199
  have : (d : ℤ) = 199 :=
    calc (d : ℤ) = Int.gcd b a := by rw [d, Int.gcd_comm]
      _ = Int.gcd b 4179 := by
        rw [a_eq_two_mul_b_sub, show 2 * b - 4179 = -(4179 - 2 * b) by ring, Int.gcd_neg,
          Int.gcd_sub_mul_right_right]
      _ = Int.gcd 4179 995 := by
        rw [Int.gcd_comm, b_eq_mul_add, add_comm, Int.gcd_add_mul_left_right]
      _ = Int.gcd 995 199 := by
        rw [Int.gcd_comm, eq_4179, add_comm, Int.gcd_add_mul_left_right]
      _ = 199 := Int.gcd_eq_right (by norm_num) ⟨5, by norm_num⟩
  exact_mod_cast this

/-- 157 と 89 は互いに素（89 × 30 + 157 × (-17) = 1）。 -/
theorem isCoprime_89_157 : IsCoprime (89 : ℤ) 157 := ⟨30, -17, by norm_num⟩

/-- ax + by = d の整数解は，整数 k を用いて (x, y) = (-17 + 89k, 30 - 157k) と表される。 -/
theorem eq_iff (x y : ℤ) :
    a * x + b * y = d ↔ ∃ k : ℤ, x = -17 + 89 * k ∧ y = 30 - 157 * k := by
  rw [part1, Nat.cast_ofNat]
  constructor
  · intro h
    -- ② - ① より a(x + 17) + b(y - 30) = 0
    have h₀ : a * (x + 17) + b * (y - 30) = 0 := by linarith [bezout]
    -- a = 199 × 157，b = 199 × 89 を代入して 199 で割ると 157(x + 17) = 89(30 - y)
    rw [a_eq, b_eq] at h₀
    have h' : 157 * (x + 17) = 89 * (30 - y) := by linarith
    -- 157 と 89 は互いに素なので x + 17 = 89k，30 - y = 157k
    obtain ⟨k, hk⟩ : (89 : ℤ) ∣ x + 17 :=
      isCoprime_89_157.dvd_of_dvd_mul_left ⟨30 - y, h'⟩
    refine ⟨k, by linarith, ?_⟩
    rw [hk] at h'
    linarith
  · rintro ⟨k, rfl, rfl⟩
    -- a(-17 + 89k) + b(30 - 157k) = (a × (-17) + b × 30) + k(89a - 157b) = 199
    rw [← bezout, a_eq, b_eq]
    ring

/-- (x, y) = (-17 + 89k, 30 - 157k) のとき 2x + y = 21k - 4 で，|21k - 4| ≤ 400 となるのは
-18 ≤ k ≤ 19 のとき。 -/
theorem abs_le_iff (k : ℤ) :
    |2 * (-17 + 89 * k) + (30 - 157 * k)| ≤ 400 ↔ k ∈ Finset.Icc (-18 : ℤ) 19 := by
  rw [Finset.mem_Icc, abs_le]
  omega

/-- 条件を満たす組全体は，k ∈ {-18, …, 19} に対する (-17 + 89k, 30 - 157k) 全体。 -/
theorem solutions_eq :
    solutions = (fun k : ℤ ↦ (-17 + 89 * k, 30 - 157 * k)) '' ↑(Finset.Icc (-18 : ℤ) 19) := by
  ext ⟨x, y⟩
  simp only [solutions, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Prod.mk.injEq]
  rw [eq_iff]
  constructor
  · rintro ⟨⟨k, rfl, rfl⟩, h⟩
    exact ⟨k, (abs_le_iff k).1 h, rfl, rfl⟩
  · rintro ⟨k, hk, rfl, rfl⟩
    exact ⟨⟨k, rfl, rfl⟩, (abs_le_iff k).2 hk⟩

/-- (2) ax + by = d と |2x + y| ≤ 400 を同時に満たす整数の組 (x, y) の総数は 38。 -/
theorem part2 : solutions.ncard = 38 := by
  rw [solutions_eq, Set.ncard_image_of_injective _ (fun k l h ↦ by
    simp only [Prod.mk.injEq] at h; omega), Set.ncard_coe_finset, Int.card_Icc]
  rfl

namespace Alt.CommonDivisor

/-- (1) 別解（公約数の性質）：199 は a，b の公約数で，a，b の公約数はすべて
a × (-17) + b × 30 = 199 を割り切るから，d = 199。 -/
theorem part1 : d = 199 := by
  rw [d, Int.gcd_eq_iff]
  refine ⟨⟨157, a_eq⟩, ⟨89, b_eq⟩, fun c hca hcb ↦ ?_⟩
  rw [Nat.cast_ofNat, ← bezout]
  exact dvd_add (dvd_mul_of_dvd_left hca _) (dvd_mul_of_dvd_left hcb _)

end Alt.CommonDivisor

namespace Alt.Factorization

/-- 157 と 89 は相異なる素数なので，最大公約数は 1。 -/
theorem gcd_157_89 : Int.gcd 157 89 = 1 := by
  have : Nat.Coprime 157 89 := (Nat.coprime_primes (by norm_num) (by norm_num)).2 (by norm_num)
  exact_mod_cast this

/-- (1) 別解（素因数分解）：a = 199 × 157，b = 199 × 89 で 157 と 89 は相異なる素数だから，
d = 199 × gcd(157, 89) = 199。 -/
theorem part1 : d = 199 := by
  rw [d, a_eq, b_eq, Int.gcd_mul_left, gcd_157_89]
  rfl

end Alt.Factorization

end NyushiMath.Tohoku.Y2025.Common.GcdSolutions
