module

public import Mathlib
import NyushiMath.Lib.Recurrence
import NyushiMath.Lib.Sum

/-!
# 早稲田大学 2025年度入試 社会科学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SocialSciences/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SocialSciences.Problem02

/-- 数列 {bₙ} は {aₙ} の階差数列：bₙ = a_{n+1} - aₙ (n = 1, 2, 3, …)。 -/
def IsDiff (a b : ℕ → ℝ) : Prop := ∀ n ≥ 1, b n = a (n + 1) - a n

/-- (1) aₙ = -1/n のとき，bₙ = 1/(n(n + 1))。 -/
theorem part1 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : ∀ n ≥ 1, a n = -1 / (n : ℝ))
    {n : ℕ} (hn : 1 ≤ n) : b n = 1 / ((n : ℝ) * (n + 1)) := by
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hn₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hab n hn, ha n hn, ha (n + 1) (by omega), Nat.cast_succ]
  field_simp
  ring

/-- 部分分数分解：k ≧ 1 のとき 1/(k(k + 1)) = 1/k - 1/(k + 1)。 -/
theorem one_div_mul_succ {k : ℕ} (hk : 1 ≤ k) :
    1 / ((k : ℝ) * (k + 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have hk₀ : (k : ℝ) ≠ 0 := by positivity
  have hk₁ : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- 隣り合う項が消し合って，Σ_{k=1}^{n-1} 1/(k(k + 1)) = 1 - 1/n。 -/
theorem sum_one_div_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, 1 / ((k : ℝ) * (k + 1)) = 1 - 1 / (n : ℝ) := by
  have h := Finset.sum_Ico_sub (fun k : ℕ ↦ -(1 / (k : ℝ))) hn
  rw [Finset.sum_congr rfl fun k hk ↦ one_div_mul_succ (Finset.mem_Ico.1 hk).1]
  convert h using 1
  · exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  · push_cast; ring

/-- (2) bₙ = 1/(n(n + 1))，a₁ = 1 のとき，aₙ = 2 - 1/n。 -/
theorem part2 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1)
    (hb : ∀ n ≥ 1, b n = 1 / ((n : ℝ) * (n + 1))) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 - 1 / (n : ℝ) := by
  rw [NyushiMath.eq_add_sum_of_succ_sub (fun k hk ↦ (hab k hk).symm) hn, ha,
    Finset.sum_congr rfl fun k hk ↦ hb k (Finset.mem_Ico.1 hk).1, sum_one_div_mul_succ hn]
  ring

/-- a₂ = a₁ + b₁ = 2。 -/
theorem a_two {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1) (hb₁ : b 1 = 1) : a 2 = 2 := by
  linarith [hab 1 le_rfl]

/-- 和の公式から，Σ_{k=1}^{n-1} k(k + 1) = n(n - 1)(n + 1)/3。 -/
theorem sum_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℝ) * (k + 1) = 1 / 3 * (n : ℝ) * (n - 1) * (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp_rw [Finset.Ico_add_one_right_eq_Icc, mul_add, mul_one, ← sq]
  rw [Finset.sum_add_distrib, NyushiMath.sum_Icc_sq, NyushiMath.sum_Icc_id]
  push_cast
  ring

/-- n ≧ 2 のとき aₙ = a₂ + Σ_{k=2}^{n-1} k(k + 1)。 -/
theorem eq_two_add_sum {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1) (hb₁ : b 1 = 1)
    (hb : ∀ n ≥ 2, b n = (n : ℝ) * (n + 1)) {n : ℕ} (hn : 2 ≤ n) :
    a n = 2 + ∑ k ∈ Finset.Ico 2 n, (k : ℝ) * (k + 1) := by
  rw [NyushiMath.eq_add_sum_of_succ_sub (fun k hk ↦ (hab k (by omega)).symm) hn,
    a_two hab ha hb₁, Finset.sum_congr rfl fun k hk ↦ hb k (Finset.mem_Ico.1 hk).1]

/-- (3) b₁ = 1，bₙ = n(n + 1) (n ≧ 2)，a₁ = 1 のとき，a₁ = 1，aₙ = n(n - 1)(n + 1)/3 (n ≧ 2)。 -/
theorem part3 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1) (hb₁ : b 1 = 1)
    (hb : ∀ n ≥ 2, b n = (n : ℝ) * (n + 1)) {n : ℕ} (hn : 1 ≤ n) :
    a n = if n = 1 then 1 else 1 / 3 * (n : ℝ) * (n - 1) * (n + 1) := by
  split_ifs with h
  · rw [h, ha]
  have hsum := sum_mul_succ hn
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at hsum
  rw [eq_two_add_sum hab ha hb₁ hb (by omega), ← hsum]
  push_cast
  ring

namespace Alt.Telescoping

/-- k(k + 1) = {k(k + 1)(k + 2) - (k - 1)k(k + 1)}/3 と直すと隣り合う項が消し合って，
n ≧ 2 のとき Σ_{k=2}^{n-1} k(k + 1) = n(n - 1)(n + 1)/3 - 2。 -/
theorem sum_mul_succ_from_two {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 2 n, (k : ℝ) * (k + 1) = 1 / 3 * (n : ℝ) * (n - 1) * (n + 1) - 2 := by
  have h := Finset.sum_Ico_sub (fun k : ℕ ↦ 1 / 3 * (k : ℝ) * (k - 1) * (k + 1)) hn
  convert h using 1
  · exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  · norm_num

/-- (3) 別解（連続する整数の積の差の和）：b₁ = 1，bₙ = n(n + 1) (n ≧ 2)，a₁ = 1 のとき，
a₁ = 1，aₙ = n(n - 1)(n + 1)/3 (n ≧ 2)。 -/
theorem part3 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1) (hb₁ : b 1 = 1)
    (hb : ∀ n ≥ 2, b n = (n : ℝ) * (n + 1)) {n : ℕ} (hn : 1 ≤ n) :
    a n = if n = 1 then 1 else 1 / 3 * (n : ℝ) * (n - 1) * (n + 1) := by
  split_ifs with h
  · rw [h, ha]
  rw [eq_two_add_sum hab ha hb₁ hb (by omega), sum_mul_succ_from_two (by omega)]
  ring

end Alt.Telescoping

namespace Alt.Induction

/-- (2) 別解（推測と数学的帰納法）：bₙ = 1/(n(n + 1))，a₁ = 1 のとき，aₙ = 2 - 1/n。 -/
theorem part2 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1)
    (hb : ∀ n ≥ 1, b n = 1 / ((n : ℝ) * (n + 1))) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => rw [ha]; norm_num
  | succ k hk ih =>
    have h := hab k hk
    rw [hb k hk, one_div_mul_succ hk] at h
    push_cast
    linarith

/-- (3) 別解（推測と数学的帰納法）：b₁ = 1，bₙ = n(n + 1) (n ≧ 2)，a₁ = 1 のとき，
a₁ = 1，aₙ = n(n - 1)(n + 1)/3 (n ≧ 2)。 -/
theorem part3 {a b : ℕ → ℝ} (hab : IsDiff a b) (ha : a 1 = 1) (hb₁ : b 1 = 1)
    (hb : ∀ n ≥ 2, b n = (n : ℝ) * (n + 1)) {n : ℕ} (hn : 1 ≤ n) :
    a n = if n = 1 then 1 else 1 / 3 * (n : ℝ) * (n - 1) * (n + 1) := by
  split_ifs with h
  · rw [h, ha]
  have hn₂ : 2 ≤ n := by omega
  clear hn h
  induction n, hn₂ using Nat.le_induction with
  | base => rw [a_two hab ha hb₁]; norm_num
  | succ k hk ih =>
    have h := hab k (by omega)
    rw [hb k hk, ih] at h
    push_cast
    linarith

end Alt.Induction

end NyushiMath.Waseda.Y2025.SocialSciences.Problem02
