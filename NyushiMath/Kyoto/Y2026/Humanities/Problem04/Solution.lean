module

public import Mathlib

/-!
# 京都大学 2026年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem04

/-- 数列 aₙ = Σ_{k=1}^{n} [log₃ k]。[x]（x 以下の最大の整数）は `Int.floor`。 -/
noncomputable def a (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, ⌊Real.logb 3 k⌋

/-- 3ʲ ≤ k < 3ʲ⁺¹ ならば [log₃ k] = j。 -/
theorem floor_logb_eq {j k : ℕ} (h₁ : 3 ^ j ≤ k) (h₂ : k < 3 ^ (j + 1)) :
    ⌊Real.logb 3 k⌋ = j := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (pow_pos (by norm_num : 0 < 3) j).trans_le h₁
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hk, Real.rpow_natCast]
    exact_mod_cast h₁
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hk, ← Nat.cast_add_one, Real.rpow_natCast]
    exact_mod_cast h₂

/-- aₙ は k = 1, …, n の和を半開区間 [1, n + 1) で書いたもの。 -/
theorem a_eq_sum_Ico (n : ℕ) : a n = ∑ k ∈ Finset.Ico 1 (n + 1), ⌊Real.logb 3 k⌋ := by
  rw [a, Finset.Ico_add_one_right_eq_Icc]

/-- 3ʲ ≤ k ≤ 3ʲ⁺¹ - 1 の 2·3ʲ 個の k で [log₃ k] = j だから，その部分の和は 2·3ʲ·j。 -/
theorem sum_block (j : ℕ) :
    ∑ k ∈ Finset.Ico (3 ^ j : ℕ) (3 ^ (j + 1)), ⌊Real.logb 3 k⌋ = 2 * 3 ^ j * (j : ℤ) := by
  rw [Finset.sum_congr rfl fun k hk ↦ floor_logb_eq (Finset.mem_Ico.1 hk).1
    (Finset.mem_Ico.1 hk).2, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have : 3 ^ (j + 1) - 3 ^ j = 2 * 3 ^ j := by omega
  rw [this]
  push_cast
  ring

/-- 区間 [3ʲ, 3ʲ⁺¹ - 1]（j = 0, …, N - 1）ごとに分けて，a_{3ᴺ-1} = Σ_{j=0}^{N-1} 2·3ʲ·j。 -/
theorem a_pow_sub_one (N : ℕ) : a (3 ^ N - 1) = ∑ j ∈ Finset.range N, 2 * 3 ^ j * (j : ℤ) := by
  rw [a_eq_sum_Ico, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Finset.sum_Ico_consecutive _ (Nat.one_le_pow _ _ (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) N.le_succ), ih, sum_block, Finset.sum_range_succ]

/-- Σ_{j=0}^{N-1} 2j·3ʲ = ((2N - 3)·3ᴺ + 3)/2。 -/
theorem sum_mul_pow (N : ℕ) :
    ∑ j ∈ Finset.range N, 2 * (3 : ℝ) ^ j * j = ((2 * N - 3) * 3 ^ N + 3) / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- (1) a₂₆ = 42。 -/
theorem part1 : a 26 = 42 := by
  rw [show 26 = 3 ^ 3 - 1 by norm_num, a_pow_sub_one]
  simp [Finset.sum_range_succ]

/-- (2) m = 3ᴺ - 1 のとき，aₘ = ((2N - 3)·3ᴺ + 3)/2。 -/
theorem part2 (N : ℕ) (_hN : 0 < N) (m : ℕ) (hm : m = 3 ^ N - 1) :
    (a m : ℝ) = ((2 * N - 3) * 3 ^ N + 3) / 2 := by
  rw [hm, a_pow_sub_one, ← sum_mul_pow]
  push_cast
  rfl

namespace Alt.LatticePoints

/-- 1 ≤ k < 3ᴺ のとき，[log₃ k] は 3ʲ ≤ k を満たす j（1 ≤ j ≤ N - 1）の個数。 -/
theorem floor_logb_eq_card {N k : ℕ} (h₁ : 1 ≤ k) (h₂ : k < 3 ^ N) :
    ⌊Real.logb 3 k⌋ = (((Finset.Ico 1 N).filter fun j ↦ 3 ^ j ≤ k).card : ℤ) := by
  have hk : k ≠ 0 := by omega
  have hpow : 3 ^ Nat.log 3 k ≤ k := Nat.pow_log_le_self 3 hk
  have hlt : k < 3 ^ (Nat.log 3 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hlN : Nat.log 3 k < N := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (hpow.trans_lt h₂)
  have : (Finset.Ico 1 N).filter (fun j ↦ 3 ^ j ≤ k) = Finset.Ico 1 (Nat.log 3 k + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hj₁, _⟩, hj⟩
      exact ⟨hj₁, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hj)⟩
    · rintro ⟨hj₁, hj⟩
      exact ⟨⟨hj₁, by omega⟩, (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hpow⟩
  rw [floor_logb_eq hpow hlt, this, Nat.card_Ico, Nat.add_sub_cancel]

/-- 和の順序を交換して（領域内の格子点を横の層 y = j ごとに数えて），
a_{3ᴺ-1} = Σ_{j=1}^{N-1} #{k : 1 ≤ k ≤ 3ᴺ - 1，3ʲ ≤ k}。 -/
theorem a_pow_sub_one_eq_sum_card (N : ℕ) :
    a (3 ^ N - 1) = ∑ j ∈ Finset.Ico 1 N,
      (((Finset.Ico 1 (3 ^ N)).filter fun k ↦ 3 ^ j ≤ k).card : ℤ) := by
  rw [a_eq_sum_Ico, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
    Finset.sum_congr rfl fun k hk ↦
      floor_logb_eq_card (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2]
  simp only [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_comm

/-- j ≤ N のとき，1 ≤ k ≤ 3ᴺ - 1 のうち 3ʲ ≤ k を満たす k は 3ᴺ - 3ʲ 個。 -/
theorem card_filter_pow_le {N j : ℕ} (hjN : j ≤ N) :
    (((Finset.Ico 1 (3 ^ N)).filter fun k ↦ 3 ^ j ≤ k).card : ℤ) = 3 ^ N - 3 ^ j := by
  have h : (Finset.Ico 1 (3 ^ N)).filter (fun k ↦ 3 ^ j ≤ k) = Finset.Ico (3 ^ j) (3 ^ N) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have := Nat.one_le_pow j 3 (by norm_num)
    omega
  rw [h, Nat.card_Ico, Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) hjN)]
  push_cast
  rfl

/-- 等比数列の和：1 ≤ N のとき Σ_{j=1}^{N-1} 3ʲ = (3ᴺ - 3)/2。 -/
theorem sum_Ico_pow {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Ico 1 N, (3 : ℝ) ^ j = (3 ^ N - 3) / 2 := by
  rw [Finset.sum_Ico_eq_sub _ hN, geom_sum_eq (by norm_num)]
  norm_num
  ring

/-- (2) 別解（格子点の数え方）：m = 3ᴺ - 1 のとき，aₘ = ((2N - 3)·3ᴺ + 3)/2。 -/
theorem part2 (N : ℕ) (hN : 0 < N) (m : ℕ) (hm : m = 3 ^ N - 1) :
    (a m : ℝ) = ((2 * N - 3) * 3 ^ N + 3) / 2 := by
  rw [hm, a_pow_sub_one_eq_sum_card, Finset.sum_congr rfl fun j hj ↦
    card_filter_pow_le (Finset.mem_Ico.1 hj).2.le]
  push_cast
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, sum_Ico_pow hN,
    Nat.cast_sub hN]
  push_cast
  ring

end Alt.LatticePoints

end NyushiMath.Kyoto.Y2026.Humanities.Problem04
