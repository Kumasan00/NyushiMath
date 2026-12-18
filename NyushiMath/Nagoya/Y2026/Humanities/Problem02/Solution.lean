module

public import Mathlib
public import NyushiMath.Nagoya.Y2026.Common.CoprimeTriples.Solution

/-!
# 名古屋大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Humanities/Problem02/README.md)

(1)(3) は理系 第3問 (1)(2) と共通。条件 (∗) と (1)(3) は `NyushiMath.Nagoya.Y2026.Common.CoprimeTriples` にある。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Humanities.Problem02

open scoped Nat
open NyushiMath.Nagoya.Y2026.Common.CoprimeTriples

/-- (1) 条件 (∗) かつ abc = 120，a ≤ b ≤ c をみたす組 (a, b, c) は
(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)。 -/
theorem part1 :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      {(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)} :=
  Common.CoprimeTriples.part1

/-- 条件 (∗) は a と b を入れ替えても変わらない。 -/
theorem cond_swap12 {a b c : ℤ} (h : Cond a b c) : Cond b a c := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  exact ⟨hb, ha, hc, by rw [Int.gcd_comm]; exact hab, hbc, hac⟩

/-- 条件 (∗) は b と c を入れ替えても変わらない。 -/
theorem cond_swap23 {a b c : ℤ} (h : Cond a b c) : Cond a c b := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  exact ⟨ha, hc, hb, hac, hab, by rw [Int.gcd_comm]; exact hbc⟩

/-- (1) より，条件 (∗) かつ abc = 120，a ≤ b ≤ c をみたす組は5組に限る。 -/
theorem eq_of_sorted {a b c : ℤ} (h : Cond a b c) (hp : a * b * c = 120) (hab : a ≤ b)
    (hbc : b ≤ c) :
    a = 1 ∧ b = 1 ∧ c = 120 ∨ a = 1 ∧ b = 3 ∧ c = 40 ∨ a = 1 ∧ b = 5 ∧ c = 24 ∨
      a = 1 ∧ b = 8 ∧ c = 15 ∨ a = 3 ∧ b = 5 ∧ c = 8 := by
  have : (a, b, c) ∈ ({(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)} :
      Set (ℤ × ℤ × ℤ)) := part1 ▸ ⟨h, hp, hab, hbc⟩
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] using this

/-- 条件 (∗) かつ abc = 120 をみたす組は，(1) の5組のいずれかを並べ替えたもの：
(1, 1, 120) の並べ替え 3 通りと，(1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8) の並べ替え
各 6 通りの計 27 組。 -/
theorem set_eq :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120} =
      (({(1, 1, 120), (1, 120, 1), (120, 1, 1),
        (1, 3, 40), (1, 40, 3), (3, 1, 40), (3, 40, 1), (40, 1, 3), (40, 3, 1),
        (1, 5, 24), (1, 24, 5), (5, 1, 24), (5, 24, 1), (24, 1, 5), (24, 5, 1),
        (1, 8, 15), (1, 15, 8), (8, 1, 15), (8, 15, 1), (15, 1, 8), (15, 8, 1),
        (3, 5, 8), (3, 8, 5), (5, 3, 8), (5, 8, 3), (8, 3, 5), (8, 5, 3)} :
        Finset (ℤ × ℤ × ℤ)) : Set (ℤ × ℤ × ℤ)) := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨h, hp⟩
    -- 小さい順に並べ替えた組に (1) を使う
    rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
      rcases le_total a c with hac | hac
    · rcases eq_of_sorted h hp hab hbc with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        decide
    · rcases eq_of_sorted h hp hab hbc with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        decide
    · rcases eq_of_sorted (cond_swap23 h) (by linear_combination hp) hac hbc with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        decide
    · rcases eq_of_sorted (cond_swap12 (cond_swap23 h)) (by linear_combination hp) hac hab with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        decide
    · rcases eq_of_sorted (cond_swap12 h) (by linear_combination hp) hab hac with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        decide
    · rcases eq_of_sorted (cond_swap23 (cond_swap12 h)) (by linear_combination hp) hbc hac with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        decide
    · rcases eq_of_sorted (cond_swap12 (cond_swap23 (cond_swap12 h)))
          (by linear_combination hp) hbc hab with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        decide
    · rcases eq_of_sorted (cond_swap12 (cond_swap23 (cond_swap12 h)))
          (by linear_combination hp) hbc hab with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        decide
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    exact ⟨by norm_num [Cond], by norm_num⟩

/-- (2) 条件 (∗) かつ abc = 120 をみたす組 (a, b, c) は 27 個。 -/
theorem part2 :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120}.ncard = 27 := by
  rw [set_eq, Set.ncard_coe_finset]
  rfl

/-- (3) N ≥ 2 のとき，条件 (∗) かつ abc = N! をみたす組 (a, b, c) の個数は 3^m
（m は N 以下の素数の個数）。 -/
theorem part3 (N : ℕ) (hN : 2 ≤ N) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ)}.ncard =
      3 ^ {p : ℕ | p.Prime ∧ p ≤ N}.ncard :=
  Common.CoprimeTriples.part2 N hN

namespace Alt.PrimePowers

/-! 120 = 2³·3·5 で，条件 (∗) より 2³，3，5 はそれぞれ a, b, c のどれか1つだけに丸ごと含まれる。
振り分け方は各 3 通りで独立なので 3³ = 27 個（`Common.CoprimeTriples.ncard_eq` を n = 120 で使う）。 -/

/-- 120 = 2³·3·5 より，120 の素因数は 2, 3, 5 の 3 個。 -/
theorem primeFactors_120 : Nat.primeFactors 120 = {2, 3, 5} := by
  have h : (120 : ℕ) = 2 ^ 3 * 3 * 5 := by norm_num
  rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
  rfl

/-- (2) 別解（素因数の振り分け）：条件 (∗) かつ abc = 120 をみたす組 (a, b, c) は 27 個。 -/
theorem part2 :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120}.ncard = 27 := by
  have h := ncard_eq (n := 120) (by norm_num)
  rw [primeFactors_120, Nat.cast_ofNat] at h
  rw [h]
  rfl

end Alt.PrimePowers

end NyushiMath.Nagoya.Y2026.Humanities.Problem02
