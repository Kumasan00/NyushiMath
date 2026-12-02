module

public import Mathlib

/-!
# 京都大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem03

/-- N は 0 以上の整数 m と 0 以上の整数 k を用いて N = 3m + pk と表すことができる。 -/
def Representable (p N : ℕ) : Prop := ∃ m k : ℕ, N = 3 * m + p * k

/-- p は 3 より大きい素数なので，p ≡ 1 または p ≡ 2 (mod 3)。 -/
theorem mod_three_of_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 3 = 1 ∨ p % 3 = 2 := by
  have h : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
    omega
  omega

/-- (1) p が 3 より大きい素数のとき，2p 以上の整数 N は N = 3m + pk（m, k は 0 以上の整数）と
表すことができる。 -/
theorem part1 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (N : ℕ) (hN : 2 * p ≤ N) :
    Representable p N := by
  -- N, N - p, N - 2p のいずれかが 3 の倍数
  rcases mod_three_of_prime hp h3 with hp3 | hp3
  · rcases (by omega : N % 3 = 0 ∨ (N - p) % 3 = 0 ∨ (N - 2 * p) % 3 = 0) with h | h | h
    · exact ⟨N / 3, 0, by omega⟩
    · exact ⟨(N - p) / 3, 1, by omega⟩
    · exact ⟨(N - 2 * p) / 3, 2, by omega⟩
  · rcases (by omega : N % 3 = 0 ∨ (N - p) % 3 = 0 ∨ (N - 2 * p) % 3 = 0) with h | h | h
    · exact ⟨N / 3, 0, by omega⟩
    · exact ⟨(N - p) / 3, 1, by omega⟩
    · exact ⟨(N - 2 * p) / 3, 2, by omega⟩

/-- (1) より，表すことができない N は 2p - 1 以下。 -/
theorem lt_of_not_representable {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {N : ℕ}
    (h : ¬ Representable p N) : N < 2 * p := by
  by_contra hN
  exact h (part1 p hp h3 N (by omega))

/-- N ≤ 2p - 1 のとき，k = 0, 1 だけを考えればよく，N が表せないのは N と N - p
（N ≥ p のとき）がいずれも 3 の倍数でないとき。 -/
theorem not_representable_iff_of_lt {p N : ℕ} (hN : N < 2 * p) :
    ¬ Representable p N ↔ N % 3 ≠ 0 ∧ (p ≤ N → (N - p) % 3 ≠ 0) := by
  constructor
  · intro h
    refine ⟨fun h0 ↦ h ⟨N / 3, 0, by omega⟩, fun hpN h1 ↦ h ⟨(N - p) / 3, 1, by omega⟩⟩
  · rintro ⟨h0, h1⟩ ⟨m, k, rfl⟩
    have hk : k < 2 := by
      by_contra hk
      have : p * 2 ≤ p * k := Nat.mul_le_mul_left p (by omega)
      omega
    interval_cases k
    · omega
    · exact h1 (by omega) (by omega)

/-- 0 ≤ i < n で i ≡ r (mod 3) となる i の個数は ⌊(n + 2 - r)/3⌋。 -/
theorem card_filter_mod_three (n r : ℕ) (hr : r < 3) :
    ((Finset.range n).filter (fun i ↦ i % 3 = r)).card = (n + 2 - r) / 3 := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      omega
    · rw [ih]
      omega

/-- 表すことができない N の集合は，0 ≤ N ≤ 2p - 1 のうち (2) の条件をみたすもの。 -/
theorem not_representable_eq {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    {N : ℕ | ¬ Representable p N} =
      ↑((Finset.range (2 * p)).filter (fun N ↦ N % 3 ≠ 0 ∧ (p ≤ N → (N - p) % 3 ≠ 0))) := by
  ext N
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
  constructor
  · intro h
    have hN := lt_of_not_representable hp h3 h
    exact ⟨hN, (not_representable_iff_of_lt hN).1 h⟩
  · rintro ⟨hN, h⟩
    exact (not_representable_iff_of_lt hN).2 h

/-- 個数は，N ≤ p - 1 で 3 の倍数でないもの（N ≡ 1, 2）と，p ≤ N ≤ 2p - 1 で N, N - p が
いずれも 3 の倍数でないもの（N - p ≡ p）の和。 -/
theorem card_not_representable {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    ((Finset.range (2 * p)).filter (fun N ↦ N % 3 ≠ 0 ∧ (p ≤ N → (N - p) % 3 ≠ 0))).card =
      ((Finset.range p).filter (fun i ↦ i % 3 = 1)).card +
        ((Finset.range p).filter (fun i ↦ i % 3 = 2)).card +
        ((Finset.range p).filter (fun i ↦ i % 3 = p % 3)).card := by
  have hp3 := mod_three_of_prime hp h3
  simp only [Finset.card_filter]
  rw [two_mul, Finset.sum_range_add]
  congr 1
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    split_ifs <;> omega
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> omega

/-- (2) N = 3m + pk（m, k は 0 以上の整数）と表すことができない 0 以上の整数 N の個数は p - 1。 -/
theorem part2 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    {N : ℕ | ¬ Representable p N}.ncard = p - 1 := by
  rw [not_representable_eq hp h3, Set.ncard_coe_finset, card_not_representable hp h3,
    card_filter_mod_three p 1 (by omega), card_filter_mod_three p 2 (by omega),
    card_filter_mod_three p (p % 3) (Nat.mod_lt _ (by omega))]
  rcases mod_three_of_prime hp h3 with h | h <;> omega

end NyushiMath.Kyoto.Y2026.Humanities.Problem03
