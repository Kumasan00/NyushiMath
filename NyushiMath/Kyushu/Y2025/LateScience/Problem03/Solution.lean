module

public import Mathlib

/-!
# 九州大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/LateScience/Problem03/README.md)

k 回の取り出しの結果は `ω : Fin k → Fin 10` で表す（`ω i` は i + 1 回目に取り出したボール）。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.LateScience.Problem03

open Finset

/-- ボール `b : Fin 10` に付けられた番号（1 番から 10 番まで）：b + 1。 -/
def num (b : Fin 10) : ℕ := b + 1

/-- P_n：k 回の取り出し方 ω（10ᵏ 通り，どれも同様に確からしい）のうち，取り出したボールに
1 番から 6 番までの番号が 1 回も含まれず，7 番の番号がちょうど n 回含まれるものの割合。 -/
def P (k n : ℕ) : ℚ :=
  #{ω : Fin k → Fin 10 | (∀ i, num (ω i) ∉ Icc 1 6) ∧ #{i | num (ω i) = 7} = n} / 10 ^ k

/-- (2)(3) の対象：k > n の範囲で P_n が最大となる n の集合。 -/
def maxIndices (k : ℕ) : Set ℕ := {n | n < k ∧ ∀ m, m < k → P k m ≤ P k n}

/-- ボールの番号が 1 番から 6 番までのどれでもないのは，ボールが 7 番から 10 番のどれかであるとき。 -/
theorem num_notMem_Icc_iff (b : Fin 10) : num b ∉ Icc 1 6 ↔ 6 ≤ (b : ℕ) := by
  simp only [num, mem_Icc]; omega

/-- 番号が 7 番であるのは，ボール `6 : Fin 10` のとき。 -/
theorem num_eq_seven_iff (b : Fin 10) : num b = 7 ↔ b = 6 := by
  simp only [num, Fin.ext_iff]; simp

/-- 7 番が出る回の集合を S（n 個）と決めると，条件を満たす取り出し方は，S の回では 7 番，
それ以外の回では 8，9，10 番のどれかを取り出すもの全体。 -/
theorem fiber_eq {k n : ℕ} (S : Finset (Fin k)) (hS : #S = n) :
    {ω ∈ ({ω : Fin k → Fin 10 | (∀ i, num (ω i) ∉ Icc 1 6) ∧ #{i | num (ω i) = 7} = n} : Finset _) |
      ({i | ω i = 6} : Finset (Fin k)) = S} =
      Fintype.piFinset (fun i ↦ if i ∈ S then ({6} : Finset (Fin 10)) else {7, 8, 9}) := by
  ext ω
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, num_notMem_Icc_iff,
    num_eq_seven_iff]
  constructor
  · rintro ⟨⟨h6, -⟩, rfl⟩ i
    by_cases hi : ω i = 6
    · simp [hi]
    · have h6i := h6 i
      have hne : (ω i : ℕ) ≠ 6 := fun h ↦ hi (Fin.ext h)
      have hi' : i ∉ ({x | ω x = 6} : Finset (Fin k)) := by simp [hi]
      have := (ω i).isLt
      simp only [hi', ↓reduceIte]
      simp only [mem_insert, mem_singleton, Fin.ext_iff]
      change (ω i : ℕ) = 7 ∨ (ω i : ℕ) = 8 ∨ (ω i : ℕ) = 9
      omega
  · intro h
    have hS' : ({i | ω i = 6} : Finset (Fin k)) = S := by
      ext i
      have := h i
      by_cases hi : i ∈ S
      · simp only [hi, ite_true, mem_singleton] at this; simp [hi, this]
      · simp only [hi, ite_false, mem_insert, mem_singleton] at this
        simp only [mem_filter, mem_univ, true_and, hi, iff_false]
        rcases this with h | h | h <;> rw [h] <;> decide
    refine ⟨⟨fun i ↦ ?_, by rw [hS', hS]⟩, hS'⟩
    have := h i
    split_ifs at this with hi
    · rw [mem_singleton.1 this]; decide
    · simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h <;> rw [h] <;> decide

/-- S の回では 7 番の 1 通り，残りの k - |S| 回では 8，9，10 番の 3 通りなので，
取り出し方は 3^(k - |S|) 通り。 -/
theorem card_piFinset_eq {k : ℕ} (S : Finset (Fin k)) :
    #(Fintype.piFinset (fun i ↦ if i ∈ S then ({6} : Finset (Fin 10)) else {7, 8, 9})) =
      3 ^ (k - #S) := by
  rw [Fintype.card_piFinset]
  have : ∀ i : Fin k, #(if i ∈ S then ({6} : Finset (Fin 10)) else {7, 8, 9}) =
      if i ∈ Sᶜ then 3 else 1 := by
    intro i; by_cases hi : i ∈ S <;> simp [hi]
  simp only [this, prod_ite_mem, univ_inter, prod_const, card_compl, Fintype.card_fin]

/-- 7 番が出る n 回の選び方が ₖCₙ 通り，残りの k - n 回はそれぞれ 3 通りなので，
条件を満たす取り出し方は ₖCₙ 3ᵏ⁻ⁿ 通り。 -/
theorem card_eq (k n : ℕ) :
    #{ω : Fin k → Fin 10 | (∀ i, num (ω i) ∉ Icc 1 6) ∧ #{i | num (ω i) = 7} = n} =
      k.choose n * 3 ^ (k - n) := by
  rw [card_eq_sum_card_fiberwise (f := fun ω ↦ ({i | ω i = 6} : Finset (Fin k)))
    (t := powersetCard n univ)]
  · rw [sum_congr rfl (fun S hS ↦ by
      rw [fiber_eq S (mem_powersetCard.1 hS).2, card_piFinset_eq, (mem_powersetCard.1 hS).2])]
    simp
  · intro ω hω
    simp only [coe_filter, Set.mem_ofPred_eq, num_eq_seven_iff] at hω
    simp [mem_powersetCard, hω.2]

/-- (2)(3) の前提：k が正の整数のとき，k > n の範囲で P_n が最大となる n は存在する。 -/
theorem maxIndices_nonempty {k : ℕ} (hk : 0 < k) : (maxIndices k).Nonempty := by
  obtain ⟨n, hn, hmax⟩ := exists_max_image (range k) (P k) ⟨0, mem_range.2 hk⟩
  exact ⟨n, mem_range.1 hn, fun m hm ↦ hmax m (mem_range.2 hm)⟩

/-- (1) P_n = ₖCₙ 3ᵏ⁻ⁿ / 10ᵏ。 -/
theorem part1 (k n : ℕ) (_hn : n < k) : P k n = k.choose n * 3 ^ (k - n) / 10 ^ k := by
  rw [P, card_eq]
  push_cast
  rfl

/-- n < k のとき P_n > 0。 -/
theorem P_pos {k n : ℕ} (hn : n < k) : 0 < P k n := by
  rw [part1 k n hn]
  have : 0 < k.choose n := Nat.choose_pos hn.le
  positivity

/-- n + 1 < k のとき P_{n+1}/P_n = (k - n)/(3(n + 1))。 -/
theorem P_succ_div {k n : ℕ} (hn : n + 1 < k) :
    P k (n + 1) / P k n = ((k : ℚ) - n) / (3 * (n + 1)) := by
  rw [part1 k (n + 1) hn, part1 k n (by omega)]
  have hc : (k.choose n : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h1 : (k.choose (n + 1) : ℚ) * (n + 1) = k.choose n * (k - n) := by
    rw [← Nat.cast_sub (by omega : n ≤ k)]
    exact_mod_cast Nat.choose_succ_right_eq k n
  have h2 : (3 : ℚ) ^ (k - n) = 3 * 3 ^ (k - (n + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2]
  field_simp
  linear_combination h1

/-- P_n ≤ P_{n+1} となるのは 4n + 3 ≤ k のとき（比 P_{n+1}/P_n が 1 以上）。 -/
theorem P_le_succ_iff {k n : ℕ} (hn : n + 1 < k) : P k n ≤ P k (n + 1) ↔ 4 * n + 3 ≤ k := by
  rw [← one_le_div (P_pos (by omega)), P_succ_div hn, one_le_div (by positivity)]
  constructor
  · intro h
    have : ((4 * n + 3 : ℕ) : ℚ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((4 * n + 3 : ℕ) : ℚ) ≤ k := by exact_mod_cast h
    push_cast at this
    linarith

/-- P_{n+1} ≤ P_n となるのは k ≤ 4n + 3 のとき（比 P_{n+1}/P_n が 1 以下）。 -/
theorem P_succ_le_iff {k n : ℕ} (hn : n + 1 < k) : P k (n + 1) ≤ P k n ↔ k ≤ 4 * n + 3 := by
  rw [← div_le_one (P_pos (by omega)), P_succ_div hn, div_le_one (by positivity)]
  constructor
  · intro h
    have : (k : ℚ) ≤ ((4 * n + 3 : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : (k : ℚ) ≤ ((4 * n + 3 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this
    linarith

/-- 4n ≤ k + 1 ならば，m ≤ n のとき P_m ≤ P_n（P_0 ≤ P_1 ≤ ⋯ ≤ P_n）。 -/
theorem P_le_of_le {k m n : ℕ} (hmn : m ≤ n) (hn : n < k) (h : 4 * n ≤ k + 1) :
    P k m ≤ P k n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega) (by omega)).trans ((P_le_succ_iff (by omega)).2 (by omega))

/-- k ≤ 4n + 3 ならば，n ≤ m < k のとき P_m ≤ P_n（P_n ≥ P_{n+1} ≥ ⋯ ≥ P_{k-1}）。 -/
theorem P_le_of_ge {k m n : ℕ} (hnm : n ≤ m) (hm : m < k) (h : k ≤ 4 * n + 3) :
    P k m ≤ P k n := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact ((P_succ_le_iff (by omega)).2 (by omega)).trans (ih (by omega))

/-- P_n が最大となるのは，n < k，k ≤ 4n + 3，4n ≤ k + 1 のとき（P_{n+1} ≤ P_n かつ P_{n-1} ≤ P_n）。 -/
theorem mem_maxIndices_iff {k n : ℕ} :
    n ∈ maxIndices k ↔ n < k ∧ k ≤ 4 * n + 3 ∧ 4 * n ≤ k + 1 := by
  constructor
  · rintro ⟨hn, hmax⟩
    refine ⟨hn, ?_, ?_⟩
    · by_cases h : n + 1 < k
      · exact (P_succ_le_iff h).1 (hmax (n + 1) h)
      · omega
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · omega
      · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        have := (P_le_succ_iff hn).1 (hmax j (by omega))
        omega
  · rintro ⟨hn, h₁, h₂⟩
    refine ⟨hn, fun m hm ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact P_le_of_le hmn hn h₂
    · exact P_le_of_ge hnm hm h₁

/-- (2) k = 100 のとき，P_n が最大となる n は 25 だけである。 -/
theorem part2 : maxIndices 100 = {25} := by
  ext n
  rw [mem_maxIndices_iff, Set.mem_singleton_iff]
  omega

/-- (3) P_n が最大となる n がちょうど 2 つ存在するのは，k を 4 で割った余りが 3 のときである。 -/
theorem part3 (k : ℕ) : (maxIndices k).ncard = 2 ↔ k % 4 = 3 := by
  rw [Set.ncard_eq_two]
  constructor
  · rintro ⟨x, y, hxy, h⟩
    have hx : x ∈ maxIndices k := by rw [h]; exact Set.mem_insert x {y}
    have hy : y ∈ maxIndices k := by rw [h]; exact Set.mem_insert_of_mem x rfl
    rw [mem_maxIndices_iff] at hx hy
    omega
  · intro h
    refine ⟨k / 4, k / 4 + 1, by omega, ?_⟩
    ext n
    rw [mem_maxIndices_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

namespace Alt.GeneratingFunction
open Polynomial

/-- 7 番を取り出した回に X，それ以外の回に 1 を掛けた積は X^(7 番が出た回数)。 -/
theorem prod_ite_eq_X_pow {k : ℕ} (ω : Fin k → Fin 10) :
    ∏ i, (if ω i = 6 then (X : ℕ[X]) else 1) = X ^ #{i | ω i = 6} := by
  rw [prod_ite]
  simp

/-- 7 番から 10 番だけを取り出す取り出し方 ω について X^(7 番が出た回数) を足し合わせると，
各回の和 X + 1 + 1 + 1 の積 (X + 3)ᵏ に等しい（展開の公式）。 -/
theorem sum_X_pow (k : ℕ) :
    ∑ ω ∈ Fintype.piFinset (fun _ : Fin k ↦ ({6, 7, 8, 9} : Finset (Fin 10))),
      (X : ℕ[X]) ^ #{i | ω i = 6} = (X + C 3) ^ k := by
  simp_rw [← prod_ite_eq_X_pow]
  rw [← prod_univ_sum (fun _ ↦ ({6, 7, 8, 9} : Finset (Fin 10)))
    (fun _ b ↦ if b = 6 then (X : ℕ[X]) else 1), prod_const, card_univ, Fintype.card_fin]
  congr 1
  simp [sum_insert]
  norm_num

/-- 条件を満たす取り出し方は，7 番から 10 番だけを取り出し，7 番がちょうど n 回出るもの。 -/
theorem filter_eq_piFinset (k n : ℕ) :
    ({ω : Fin k → Fin 10 | (∀ i, num (ω i) ∉ Icc 1 6) ∧ #{i | num (ω i) = 7} = n} : Finset _) =
      {ω ∈ Fintype.piFinset (fun _ : Fin k ↦ ({6, 7, 8, 9} : Finset (Fin 10))) |
        #{i | ω i = 6} = n} := by
  ext ω
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, num_notMem_Icc_iff,
    num_eq_seven_iff]
  have key : ∀ b : Fin 10, 6 ≤ (b : ℕ) ↔ b ∈ ({6, 7, 8, 9} : Finset (Fin 10)) := by decide
  simp only [key]

/-- 条件を満たす取り出し方の数は (X + 3)ᵏ の Xⁿ の係数。 -/
theorem card_eq_coeff (k n : ℕ) :
    #{ω : Fin k → Fin 10 | (∀ i, num (ω i) ∉ Icc 1 6) ∧ #{i | num (ω i) = 7} = n} =
      ((X + C 3 : ℕ[X]) ^ k).coeff n := by
  rw [← sum_X_pow, finsetSum_coeff, filter_eq_piFinset]
  simp_rw [coeff_X_pow]
  rw [card_filter]
  simp_rw [eq_comm]

/-- (1) 別解（母関数）：P_n = ₖCₙ 3ᵏ⁻ⁿ / 10ᵏ。(X + 3)ᵏ を展開して Xⁿ の係数を比べる。 -/
theorem part1 (k n : ℕ) (_hn : n < k) : P k n = k.choose n * 3 ^ (k - n) / 10 ^ k := by
  rw [P, card_eq_coeff, coeff_X_add_C_pow]
  push_cast
  ring

end Alt.GeneratingFunction

end NyushiMath.Kyushu.Y2025.LateScience.Problem03
