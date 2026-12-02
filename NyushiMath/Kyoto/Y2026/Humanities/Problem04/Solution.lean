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

end NyushiMath.Kyoto.Y2026.Humanities.Problem04
