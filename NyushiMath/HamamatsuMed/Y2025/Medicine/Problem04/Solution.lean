module

public import Mathlib

/-!
# 浜松医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2025.Medicine.Problem04

/-- p(n)：n より大きく n + 50 より小さい素数の個数。 -/
def p (n : ℕ) : ℕ := {q ∈ Finset.Ioo n (n + 50) | q.Prime}.card

/-- 1 より大きく 51 より小さい素数は 2, 3, 5, …, 47。 -/
theorem primes_eq : {q ∈ Finset.Ioo 1 (1 + 50) | q.Prime} =
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} := by
  decide

/-- (1) p(1) = 15 である。 -/
theorem part1 : p 1 = 15 := by
  rw [p, primes_eq]
  rfl

/-- 2 ≦ k ≦ 50 のとき，50! + k は k の倍数で k より大きいから，素数でない。 -/
theorem not_prime_factorial_add {k : ℕ} (h₂ : 2 ≤ k) (h₅₀ : k ≤ 50) :
    ¬ (Nat.factorial 50 + k).Prime := by
  have hdvd : k ∣ Nat.factorial 50 + k :=
    (Nat.dvd_factorial (by lia) h₅₀).add (dvd_refl k)
  have hpos := Nat.factorial_pos 50
  exact Nat.not_prime_of_dvd_of_lt hdvd h₂ (by lia)

/-- (2) p(50! + 1) = 0 である。 -/
theorem part2 : p (Nat.factorial 50 + 1) = 0 := by
  rw [p, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq
  rw [Finset.mem_Ioo] at hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show Nat.factorial 50 ≤ q by lia)
  exact not_prime_factorial_add (by lia) (by lia)

/-- p(n) と p(n + 1) で数える範囲は，n + 1 と n + 50 を除いて共通である。素数なら 1，素数でなければ
0 とする関数を f とすると，p(n) + f(n + 50) = f(n + 1) + p(n + 1)。 -/
theorem p_add_eq (n : ℕ) :
    p n + (if (n + 50).Prime then 1 else 0) = (if (n + 1).Prime then 1 else 0) + p (n + 1) := by
  -- 両辺とも n + 1 以上 n + 50 以下の素数の個数
  have hl : insert (n + 50) (Finset.Ioo n (n + 50)) = Finset.Icc (n + 1) (n + 50) := by
    ext; simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_Icc]; lia
  have hr : insert (n + 1) (Finset.Ioo (n + 1) (n + 1 + 50)) = Finset.Icc (n + 1) (n + 50) := by
    ext; simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_Icc]; lia
  have hl' := Finset.sum_insert (f := fun q ↦ if q.Prime then 1 else 0)
    (Finset.right_notMem_Ioo (a := n) (b := n + 50))
  have hr' := Finset.sum_insert (f := fun q ↦ if q.Prime then 1 else 0)
    (Finset.left_notMem_Ioo (a := n + 1) (b := n + 1 + 50))
  rw [hl] at hl'
  rw [hr] at hr'
  rw [p, p, Finset.card_filter, Finset.card_filter, add_comm, ← hl', hr']

/-- (3) すべての自然数 n に対して |p(n) - p(n + 1)| ≦ 1 である。 -/
theorem part3 {n : ℕ} (_hn : 1 ≤ n) : |(p n : ℤ) - p (n + 1)| ≤ 1 := by
  have h := p_add_eq n
  rw [abs_le]
  split_ifs at h <;> lia

/-- p(n) ≧ 1 かつ p(n + 1) = 0 となる自然数 n が存在する（p(1) > 0，p(50! + 1) = 0 だから）。 -/
theorem exists_pos_and_eq_zero : ∃ n, 1 ≤ n ∧ 1 ≤ p n ∧ p (n + 1) = 0 := by
  by_contra! h
  -- なければ，p(1) ≧ 1 から順に p(n) ≧ 1 となり，p(50! + 1) = 0 に反する
  have hpos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ p n := by
    induction n, hn using Nat.le_induction with
    | base => rw [part1]; norm_num
    | succ n hn ih => exact Nat.one_le_iff_ne_zero.2 (h n hn ih)
  exact Nat.one_le_iff_ne_zero.1 (hpos _ (Nat.le_add_left 1 _)) part2

/-- (4) p(n) = 1 となる自然数 n が存在する。 -/
theorem part4 : ∃ n, 1 ≤ n ∧ p n = 1 := by
  obtain ⟨n, hn, hpos, hzero⟩ := exists_pos_and_eq_zero
  -- p(n) ≧ 2 なら p(n) - p(n + 1) ≧ 2 となり，(3) に反する
  have h := (abs_le.1 (part3 hn)).2
  exact ⟨n, hn, by lia⟩

/-! ### 別解 -/

namespace Alt.LargestPrime

/-- 50! + 1 以下の最大の素数 q が存在し，q より大きい素数は 50! + 51 以上である。 -/
theorem exists_largest_prime :
    ∃ q, q.Prime ∧ q ≤ Nat.factorial 50 + 1 ∧
      ∀ r, r.Prime → q < r → Nat.factorial 50 + 51 ≤ r := by
  have h₂ : 2 ≤ Nat.factorial 50 + 1 := by
    have := Nat.factorial_pos 50
    lia
  refine ⟨Nat.findGreatest Nat.Prime (Nat.factorial 50 + 1),
    Nat.findGreatest_spec h₂ Nat.prime_two, Nat.findGreatest_le _, fun r hr hlt ↦ ?_⟩
  by_contra! hr'
  -- 50! + 2 以上 50! + 50 以下の数は素数でないから，r ≦ 50! + 1 となり，最大性に反する
  have hle : r ≤ Nat.factorial 50 + 1 := by
    by_contra! hgt
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show Nat.factorial 50 ≤ r by lia)
    exact not_prime_factorial_add (by lia) (by lia) hr
  exact Nat.findGreatest_is_greatest hlt hle hr

/-- (4) 別解（最大の素数）：50! + 1 以下の最大の素数を q とすると，n = q - 1 で p(n) = 1 となる。 -/
theorem part4 : ∃ n, 1 ≤ n ∧ p n = 1 := by
  obtain ⟨q, hq, hle, hnext⟩ := exists_largest_prime
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq.one_le
  refine ⟨n, by have := hq.two_le; lia, ?_⟩
  -- n より大きく n + 50 より小さい素数は q = n + 1 だけ
  rw [p, Finset.card_eq_one]
  refine ⟨n + 1, Finset.ext fun r ↦ ?_⟩
  rw [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hnr, hrn⟩, hr⟩
    by_contra hne
    have := hnext r hr (by lia)
    lia
  · rintro rfl
    exact ⟨by lia, hq⟩

end Alt.LargestPrime

namespace Alt.Descent

/-- (4) 別解（背理法）：p(n) = 1 となる n がないとすると，p(50! + 1) = 0 から (3) により順に
p(50!) = 0，…，p(1) = 0 となり，p(1) = 15 に反する。 -/
theorem part4 : ∃ n, 1 ≤ n ∧ p n = 1 := by
  by_contra! h
  have hzero (n : ℕ) (hn : n ≤ Nat.factorial 50 + 1) : 1 ≤ n → p n = 0 := by
    induction hn using Nat.decreasingInduction with
    | self => exact fun _ ↦ part2
    | of_succ n _ ih =>
      intro hn
      have h₁ := h n hn
      have h₂ := (abs_le.1 (part3 hn)).2
      rw [ih (Nat.le_add_left 1 n)] at h₂
      lia
  have h₁ := hzero 1 (Nat.le_add_left 1 _) le_rfl
  rw [part1] at h₁
  norm_num at h₁

end Alt.Descent

end NyushiMath.HamamatsuMed.Y2025.Medicine.Problem04
