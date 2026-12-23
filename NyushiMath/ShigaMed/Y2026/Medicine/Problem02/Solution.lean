module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 滋賀医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2026/Medicine/Problem02/README.md)

数 c が書かれたカードを `c : Fin 10` で表す。3 回の操作で取り出したカードの列を
`ω : Fin 3 → Fin 10` で表す（`ω k` は k + 1 回目に出た数 a_{k+1}）。
取り出したカードはもとに戻すので，10³ 通りの列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2026.Medicine.Problem02

open Finset

/-- 事象 E の確率：3 回の操作で取り出したカードの 10³ 通りの列 ω（どれも同様に確からしい）の
うち E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 10) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 10 ^ 3

/-- 0 から 9 までの整数のうち素数でないものは 0，1，4，6，8，9 の 6 個。 -/
theorem card_not_prime : #{c : Fin 10 | ¬(c : ℕ).Prime} = 6 := by
  have h : ({c : Fin 10 | ¬(c : ℕ).Prime} : Finset (Fin 10)) = {0, 1, 4, 6, 8, 9} := by
    ext c
    fin_cases c <;> norm_num
  rw [h]
  rfl

/-- a₁，a₂，a₃ がすべて素数でない列は 6³ 通り。 -/
theorem card_forall_not_prime :
    #{ω : Fin 3 → Fin 10 | ∀ k, ¬(ω k : ℕ).Prime} = 6 ^ 3 := by
  rw [NyushiMath.card_forall fun (_ : Fin 3) (c : Fin 10) ↦ ¬(c : ℕ).Prime]
  simp only [card_not_prime, prod_const, card_univ, Fintype.card_fin]

/-- (1) a₁，a₂，a₃ の中に素数が含まれる確率は 98/125。 -/
theorem part1 : prob (fun ω ↦ ∃ k, (ω k : ℕ).Prime) = 98 / 125 := by
  -- 余事象は，3 回とも素数でない数が出ること。
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3 → Fin 10)))
    (fun ω ↦ ∃ k, (ω k : ℕ).Prime)
  simp only [not_exists] at h
  rw [card_forall_not_prime, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  have h' : #{ω : Fin 3 → Fin 10 | ∃ k, (ω k : ℕ).Prime} = 784 := by omega
  rw [prob, h']
  norm_num

/-- 0 以上の整数 a，b について，a < b で b が a の倍数のとき，b = am（a ≧ 1，m ≧ 2）と表せる。 -/
theorem exists_eq_mul_of_lt_of_dvd {a b : ℕ} (h : a < b) (hd : a ∣ b) :
    ∃ m, b = a * m ∧ 1 ≤ a ∧ 2 ≤ m := by
  obtain ⟨m, rfl⟩ := hd
  refine ⟨m, rfl, Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    simp at h
  · by_contra! hm
    exact absurd (Nat.mul_le_mul_left a (Nat.le_of_lt_succ hm)) (by omega)

/-- a₁ < a₂ < a₃，a₁ ∣ a₂，a₂ ∣ a₃ を満たす列は (1, 2, 4)，(1, 2, 6)，(1, 2, 8)，(1, 3, 6)，
(1, 3, 9)，(1, 4, 8)，(2, 4, 8) の 7 通り。a₁ = l，a₂ = lm，a₃ = lmn（l ≧ 1，m ≧ 2，n ≧ 2）
とおいて lmn ≦ 9 を満たす (l, m, n) を数える。 -/
theorem card_lt_lt :
    #{ω : Fin 3 → Fin 10 | ((ω 0 : ℕ) < (ω 1 : ℕ) ∧ (ω 1 : ℕ) < (ω 2 : ℕ)) ∧
      (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)} = 7 := by
  have h : ({ω : Fin 3 → Fin 10 | ((ω 0 : ℕ) < (ω 1 : ℕ) ∧ (ω 1 : ℕ) < (ω 2 : ℕ)) ∧
      (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)} : Finset (Fin 3 → Fin 10)) =
      {![1, 2, 4], ![1, 2, 6], ![1, 2, 8], ![1, 3, 6], ![1, 3, 9], ![1, 4, 8], ![2, 4, 8]} := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
      obtain ⟨m, hm, hl, hm2⟩ := exists_eq_mul_of_lt_of_dvd h₁ h₃
      obtain ⟨n, hn, -, hn2⟩ := exists_eq_mul_of_lt_of_dvd h₂ h₄
      have h9 : (ω 2 : ℕ) ≤ 9 := by omega
      have hω : ∀ a b c : Fin 10, (ω 0 : ℕ) = a → (ω 1 : ℕ) = b → (ω 2 : ℕ) = c →
          ω = ![a, b, c] := fun a b c ha hb hc ↦ by
        ext i
        fin_cases i <;> assumption
      generalize (ω 0 : ℕ) = l at *
      generalize (ω 1 : ℕ) = b at *
      generalize (ω 2 : ℕ) = c at *
      subst hm hn
      -- lmn ≦ 9 から l ≦ 2，m ≦ 4，n ≦ 4。
      have hl' : l ≤ 2 := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left l hm2) hn2]
      have hm' : m ≤ 4 := by nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_right m hl) hn2]
      have hn' : n ≤ 4 := by nlinarith [Nat.mul_le_mul_right n (Nat.mul_le_mul hl hm2)]
      interval_cases l <;> interval_cases m <;> interval_cases n <;> first
        | omega
        | simp [hω 1 2 4 rfl rfl rfl]
        | simp [hω 1 2 6 rfl rfl rfl]
        | simp [hω 1 2 8 rfl rfl rfl]
        | simp [hω 1 3 6 rfl rfl rfl]
        | simp [hω 1 3 9 rfl rfl rfl]
        | simp [hω 1 4 8 rfl rfl rfl]
        | simp [hω 2 4 8 rfl rfl rfl]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  rw [h]
  rfl

/-- (2) a₁ < a₂ < a₃ であり，a₂ が a₁ の倍数，かつ a₃ が a₂ の倍数である確率は 7/1000。 -/
theorem part2 :
    prob (fun ω ↦ ((ω 0 : ℕ) < (ω 1 : ℕ) ∧ (ω 1 : ℕ) < (ω 2 : ℕ)) ∧
      (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) = 7 / 1000 := by
  rw [prob, card_lt_lt]
  norm_num

/-- b ≠ 0 が a の倍数で a < b でないなら，a = b。 -/
theorem eq_of_dvd_of_not_lt {a b : Fin 10} (hb : b ≠ 0) (hd : (a : ℕ) ∣ (b : ℕ))
    (h : ¬(a : ℕ) < (b : ℕ)) : a = b := by
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hb)) hd
  exact Fin.ext (by omega)

/-- 1 桁の整数の組 (a, b) で，a < b かつ b が a の倍数であるものは，(1, 2)，…，(1, 9)，
(2, 4)，(2, 6)，(2, 8)，(3, 6)，(3, 9)，(4, 8) の 14 通り。 -/
theorem card_pair_lt :
    #{p : Fin 10 × Fin 10 | (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.1 : ℕ) ∣ (p.2 : ℕ)} = 14 := by
  have h : ({p : Fin 10 × Fin 10 | (p.1 : ℕ) < (p.2 : ℕ) ∧ (p.1 : ℕ) ∣ (p.2 : ℕ)} :
      Finset (Fin 10 × Fin 10)) =
      {(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
        (2, 4), (2, 6), (2, 8), (3, 6), (3, 9), (4, 8)} := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
      Fin.ext_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨m, hm, ha, hm2⟩ := exists_eq_mul_of_lt_of_dvd h₁ h₂
      have h9 : (b : ℕ) ≤ 9 := by omega
      rw [hm] at h9 ⊢
      generalize (a : ℕ) = a at *
      -- am ≦ 9，m ≧ 2 から a ≦ 4。a の値ごとに m を調べる。
      have ha' : a ≤ 4 := by nlinarith
      interval_cases a <;> simp <;> omega
    · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> rw [h.1, h.2] <;> decide
  rw [h]
  rfl

/-- 1 桁の整数の組 (a, b) で，b ≠ 0 かつ b が a の倍数であるものは，a < b である 14 通りと
a = b である 9 通りの，合わせて 23 通り。 -/
theorem card_pair_dvd :
    #{p : Fin 10 × Fin 10 | p.2 ≠ 0 ∧ (p.1 : ℕ) ∣ (p.2 : ℕ)} = 23 := by
  rw [← card_filter_add_card_filter_not fun p : Fin 10 × Fin 10 ↦ (p.1 : ℕ) < (p.2 : ℕ),
    filter_filter, filter_filter]
  have h₁ : #{p : Fin 10 × Fin 10 | (p.2 ≠ 0 ∧ (p.1 : ℕ) ∣ (p.2 : ℕ)) ∧ (p.1 : ℕ) < (p.2 : ℕ)} =
      14 := by
    rw [← card_pair_lt]
    refine congrArg card (filter_congr fun p _ ↦ ?_)
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨by omega, h.2⟩, h.1⟩⟩
  have h₂ : #{p : Fin 10 × Fin 10 | (p.2 ≠ 0 ∧ (p.1 : ℕ) ∣ (p.2 : ℕ)) ∧ ¬(p.1 : ℕ) < (p.2 : ℕ)} =
      #{a : Fin 10 | a ≠ 0} := by
    refine card_nbij' (fun p ↦ p.1) (fun a ↦ (a, a)) ?_ ?_ ?_ ?_
    all_goals simp only [Set.MapsTo, Set.LeftInvOn, coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq, ne_eq, Fin.ext_iff, Fin.val_zero, Prod.forall, Prod.mk.injEq]
    · rintro a b ⟨⟨hb, hd⟩, hlt⟩
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd
      omega
    · exact fun a ha ↦ ⟨⟨ha, dvd_rfl⟩, lt_irrefl _⟩
    · rintro a b ⟨⟨hb, hd⟩, hlt⟩
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd
      omega
    · simp
  rw [h₁, h₂, filter_ne' univ, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- [1] a₂ = 0 のとき，a₃ = 0（0 の倍数は 0 だけ）で，a₁ は何でもよい（0 はすべての整数の倍数）から
10 通り。 -/
theorem card_snd_eq_zero :
    #{ω : Fin 3 → Fin 10 | ((ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) ∧ ω 1 = 0} = 10 := by
  refine Eq.trans ?_ (card_fin 10)
  refine card_nbij' (fun ω ↦ ω 0) (fun a ↦ ![a, 0, 0]) (by simp) ?_ ?_ (by simp [Set.LeftInvOn])
  · intro a _
    simp
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
    obtain ⟨⟨-, h⟩, h₁⟩ := hω
    rw [h₁, Fin.val_zero, zero_dvd_iff] at h
    have h₂ : ω 2 = 0 := Fin.ext h
    funext i
    fin_cases i
    exacts [rfl, h₁.symm, h₂.symm]

/-- [2] a₂ ≠ 0，a₃ = 0 のとき，a₃ は必ず a₂ の倍数だから，a₂ が a₁ の倍数である組 (a₁, a₂) を数えて
23 通り。 -/
theorem card_snd_ne_zero_thd_eq_zero :
    #{ω : Fin 3 → Fin 10 | (((ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) ∧ ω 1 ≠ 0) ∧
      ω 2 = 0} = 23 := by
  rw [← card_pair_dvd]
  refine card_nbij' (fun ω ↦ (ω 0, ω 1)) (fun p ↦ ![p.1, p.2, 0]) ?_ ?_ ?_
    (by simp [Set.LeftInvOn])
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
    exact ⟨hω.1.2, hω.1.1.1⟩
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨⟨hp.2, dvd_zero _⟩, hp.1⟩, rfl⟩
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
    ext i
    fin_cases i <;> simp [hω.2]

/-- [3] a₃ ≠ 0（このとき a₂ ≠ 0）で a₁ < a₂ のとき，a₂ < a₃ なら (2) の 7 通り，a₂ = a₃ なら組
(a₁, a₂) を数えて 14 通りで，合わせて 21 通り。 -/
theorem card_thd_ne_zero_lt :
    #{ω : Fin 3 → Fin 10 | ((((ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) ∧ ω 1 ≠ 0) ∧
      ω 2 ≠ 0) ∧ (ω 0 : ℕ) < (ω 1 : ℕ)} = 21 := by
  rw [← card_filter_add_card_filter_not fun ω : Fin 3 → Fin 10 ↦ (ω 1 : ℕ) < (ω 2 : ℕ),
    filter_filter, filter_filter]
  have h₁ : #{ω : Fin 3 → Fin 10 | ((((((ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) ∧
      ω 1 ≠ 0) ∧ ω 2 ≠ 0) ∧ (ω 0 : ℕ) < (ω 1 : ℕ)) ∧ (ω 1 : ℕ) < (ω 2 : ℕ))} = 7 := by
    rw [← card_lt_lt]
    refine congrArg card (filter_congr fun ω _ ↦ ?_)
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    exact ⟨fun h ↦ ⟨⟨h.1.2, h.2⟩, h.1.1.1.1⟩,
      fun h ↦ ⟨⟨⟨⟨h.2, by omega⟩, by omega⟩, h.1.1⟩, h.1.2⟩⟩
  have h₂ : #{ω : Fin 3 → Fin 10 | ((((((ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) ∧
      ω 1 ≠ 0) ∧ ω 2 ≠ 0) ∧ (ω 0 : ℕ) < (ω 1 : ℕ)) ∧ ¬(ω 1 : ℕ) < (ω 2 : ℕ))} = 14 := by
    rw [← card_pair_lt]
    refine card_nbij' (fun ω ↦ (ω 0, ω 1)) (fun p ↦ ![p.1, p.2, p.2]) ?_ ?_ ?_
      (by simp [Set.LeftInvOn])
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      exact ⟨hω.1.2, hω.1.1.1.1.1⟩
    · intro p hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      have h0 : p.2 ≠ 0 := Fin.val_ne_zero_iff.1 (by omega)
      exact ⟨⟨⟨⟨⟨hp.2, dvd_rfl⟩, h0⟩, h0⟩, hp.1⟩, lt_irrefl _⟩
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
      have h := eq_of_dvd_of_not_lt hω.1.1.2 hω.1.1.1.1.2 hω.2
      ext i
      fin_cases i <;> simp [h]
  rw [h₁, h₂]

/-- [3] a₃ ≠ 0 で a₁ < a₂ でないとき，a₁ = a₂ だから，a₃ が a₂ の倍数である組 (a₂, a₃) を数えて
23 通り。 -/
theorem card_thd_ne_zero_not_lt :
    #{ω : Fin 3 → Fin 10 | ((((ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) ∧ ω 1 ≠ 0) ∧
      ω 2 ≠ 0) ∧ ¬(ω 0 : ℕ) < (ω 1 : ℕ)} = 23 := by
  rw [← card_pair_dvd]
  refine card_nbij' (fun ω ↦ (ω 1, ω 2)) (fun p ↦ ![p.1, p.1, p.2]) ?_ ?_ ?_
    (by simp [Set.LeftInvOn])
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
    exact ⟨hω.1.2, hω.1.1.1.2⟩
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    refine ⟨⟨⟨⟨dvd_rfl, hp.2⟩, fun h0 ↦ hp.1 ?_⟩, hp.1⟩, lt_irrefl _⟩
    -- 0 の倍数は 0 だけなので，a₃ ≠ 0 なら a₂ ≠ 0。
    have h0' : p.1 = 0 := h0
    have h := hp.2
    rw [h0', Fin.val_zero, zero_dvd_iff] at h
    exact Fin.ext h
  · intro ω hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
    have h := eq_of_dvd_of_not_lt hω.1.1.2 hω.1.1.1.1 hω.2
    funext i
    fin_cases i
    exacts [h.symm, rfl, rfl]

/-- (3) a₂ が a₁ の倍数であり，かつ a₃ が a₂ の倍数である確率は 77/1000。 -/
theorem part3 :
    prob (fun ω ↦ (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) = 77 / 1000 := by
  rw [prob, ← card_filter_add_card_filter_not fun ω : Fin 3 → Fin 10 ↦ ω 1 = 0,
    filter_filter, filter_filter, card_snd_eq_zero,
    ← card_filter_add_card_filter_not fun ω : Fin 3 → Fin 10 ↦ ω 2 = 0,
    filter_filter, filter_filter, card_snd_ne_zero_thd_eq_zero,
    ← card_filter_add_card_filter_not fun ω : Fin 3 → Fin 10 ↦ (ω 0 : ℕ) < (ω 1 : ℕ),
    filter_filter, filter_filter, card_thd_ne_zero_lt, card_thd_ne_zero_not_lt]
  norm_num

namespace Alt.MiddleTerm

/-- a₂ の値 b で場合分けする：a₁ と a₂ の条件 P，a₂ と a₃ の条件 Q をともに満たす列の個数は，
b ごとの (P a b を満たす a の個数) × (Q b c を満たす c の個数) の和。 -/
theorem card_eq_sum_mul (P Q : Fin 10 → Fin 10 → Prop) [∀ a b, Decidable (P a b)]
    [∀ b c, Decidable (Q b c)] :
    #{ω : Fin 3 → Fin 10 | P (ω 0) (ω 1) ∧ Q (ω 1) (ω 2)} =
      ∑ b, #{a | P a b} * #{c | Q b c} := by
  rw [card_eq_sum_card_fiberwise (f := fun ω ↦ ω 1) (t := univ) fun _ _ ↦ by simp]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← card_product]
  refine card_nbij' (fun ω ↦ (ω 0, ω 2)) (fun p ↦ ![p.1, b, p.2]) ?_ ?_ ?_
    (by simp [Set.LeftInvOn])
  · intro ω hω
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
    obtain ⟨⟨h₁, h₂⟩, rfl⟩ := hω
    simp [h₁, h₂]
  · intro p hp
    simpa using hp
  · intro ω hω
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω
    ext i
    fin_cases i <;> simp [hω.2]

/-- b ≠ 0 のとき，1 桁の整数 a で b が a の倍数であるものの個数は，b の正の約数の個数。 -/
theorem card_dvd {b : Fin 10} (hb : b ≠ 0) :
    #{a : Fin 10 | (a : ℕ) ∣ (b : ℕ)} = #(b : ℕ).divisors := by
  have hb' : (b : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 hb
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext d
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, Nat.mem_divisors]
  constructor
  · rintro ⟨a, h, rfl⟩
    exact ⟨h, hb'⟩
  · rintro ⟨h, -⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb') h
    exact ⟨⟨d, by omega⟩, h, rfl⟩

/-- 1 桁の整数 a で a < b かつ b が a の倍数であるものの個数は，b の b 以外の正の約数の個数
（b = 0 なら 0 個）。 -/
theorem card_lt_dvd (b : Fin 10) :
    #{a : Fin 10 | (a : ℕ) < (b : ℕ) ∧ (a : ℕ) ∣ (b : ℕ)} = #(b : ℕ).properDivisors := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext d
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
    Nat.mem_properDivisors]
  constructor
  · rintro ⟨a, h, rfl⟩
    exact h.symm
  · rintro ⟨h, h'⟩
    exact ⟨⟨d, by omega⟩, ⟨h', h⟩, rfl⟩

/-- b ≠ 0 のとき，1 桁の整数で b の倍数であるものは bk（0 ≦ k ≦ ⌊9/b⌋）の ⌊9/b⌋ + 1 個。 -/
theorem card_multiple {b : Fin 10} (hb : b ≠ 0) :
    #{c : Fin 10 | (b : ℕ) ∣ (c : ℕ)} = 9 / (b : ℕ) + 1 := by
  have hb' : 0 < (b : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hb)
  rw [← card_map Fin.valEmbedding, ← card_range (9 / (b : ℕ) + 1),
    ← card_image_of_injective (f := fun k ↦ (b : ℕ) * k) (range _)
      fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hb' h]
  congr 1
  ext d
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_image, mem_range,
    Nat.lt_succ_iff, Nat.le_div_iff_mul_le hb']
  constructor
  · rintro ⟨c, ⟨k, hk⟩, rfl⟩
    exact ⟨k, by rw [mul_comm]; omega, hk.symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨b * k, by rw [mul_comm]; omega⟩, dvd_mul_right _ _, rfl⟩

/-- b ≠ 0 のとき，1 桁の整数で b より大きい b の倍数は bk（2 ≦ k ≦ ⌊9/b⌋）。 -/
theorem card_lt_multiple {b : Fin 10} (hb : b ≠ 0) :
    #{c : Fin 10 | (b : ℕ) < (c : ℕ) ∧ (b : ℕ) ∣ (c : ℕ)} = #(Icc 2 (9 / (b : ℕ))) := by
  have hb' : 0 < (b : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 hb)
  rw [← card_map Fin.valEmbedding, ← card_image_of_injective (f := fun k ↦ (b : ℕ) * k) (Icc 2 _)
      fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hb' h]
  congr 1
  ext d
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_image, mem_Icc,
    Nat.le_div_iff_mul_le hb']
  constructor
  · rintro ⟨c, ⟨hlt, hd⟩, rfl⟩
    obtain ⟨k, hk, -, hk2⟩ := exists_eq_mul_of_lt_of_dvd hlt hd
    exact ⟨k, ⟨hk2, by rw [mul_comm]; omega⟩, hk.symm⟩
  · rintro ⟨k, ⟨hk2, hk⟩, rfl⟩
    exact ⟨⟨b * k, by rw [mul_comm]; omega⟩, ⟨by nlinarith, dvd_mul_right _ _⟩, rfl⟩

/-- (2) 別解（a₂ の値で場合分け）：a₁ < a₂ < a₃ であり，a₂ が a₁ の倍数，かつ a₃ が a₂ の倍数である
確率は 7/1000。 -/
theorem part2 :
    prob (fun ω ↦ ((ω 0 : ℕ) < (ω 1 : ℕ) ∧ (ω 1 : ℕ) < (ω 2 : ℕ)) ∧
      (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) = 7 / 1000 := by
  have h : #{ω : Fin 3 → Fin 10 | ((ω 0 : ℕ) < (ω 1 : ℕ) ∧ (ω 1 : ℕ) < (ω 2 : ℕ)) ∧
      (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)} = 7 := by
    simp only [and_and_and_comm (a := (_ : ℕ) < _)]
    rw [card_eq_sum_mul (fun a b ↦ (a : ℕ) < (b : ℕ) ∧ (a : ℕ) ∣ (b : ℕ))
        fun b c ↦ (b : ℕ) < (c : ℕ) ∧ (b : ℕ) ∣ (c : ℕ), Fin.sum_univ_succ]
    -- a₂ = 0 のとき，a₁ < a₂ となる a₁ はない。
    rw [card_lt_dvd 0, Fin.val_zero, Nat.properDivisors_zero, card_empty, zero_mul, zero_add,
      sum_congr rfl fun b _ ↦ by rw [card_lt_dvd, card_lt_multiple (Fin.succ_ne_zero b)]]
    -- a₂ = 1，2，…，9 の順に 0·8 + 1·3 + 1·2 + 2·1 + 0 + … + 0。
    decide
  rw [prob, h]
  norm_num

/-- (3) 別解（a₂ の値で場合分け）：a₂ が a₁ の倍数であり，かつ a₃ が a₂ の倍数である確率は
77/1000。 -/
theorem part3 :
    prob (fun ω ↦ (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) = 77 / 1000 := by
  have h : #{ω : Fin 3 → Fin 10 | (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)} = 77 := by
    rw [card_eq_sum_mul (fun a b ↦ (a : ℕ) ∣ (b : ℕ)) fun b c ↦ (b : ℕ) ∣ (c : ℕ),
      Fin.sum_univ_succ]
    -- a₂ = 0 のとき，a₁ は 10 通り，a₃ は 0 の 1 通り。
    have h₁ : #{a : Fin 10 | (a : ℕ) ∣ ((0 : Fin 10) : ℕ)} = 10 := by simp
    have h₂ : #{c : Fin 10 | ((0 : Fin 10) : ℕ) ∣ (c : ℕ)} = 1 := by
      simp [filter_eq']
    rw [h₁, h₂, sum_congr rfl fun b _ ↦ by
      rw [card_dvd (Fin.succ_ne_zero b), card_multiple (Fin.succ_ne_zero b)]]
    -- a₂ = 1，2，…，9 の順に 1·10 + 2·5 + 2·4 + 3·3 + 2·2 + 4·2 + 2·2 + 4·2 + 3·2 = 67。
    decide
  rw [prob, h]
  norm_num

end Alt.MiddleTerm

end NyushiMath.ShigaMed.Y2026.Medicine.Problem02
