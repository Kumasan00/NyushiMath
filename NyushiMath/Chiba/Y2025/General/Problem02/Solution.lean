module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 千葉大学 2025年度入試 文理共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem02

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 事象 E の確率：さいころを n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- 出る目の総和。 -/
def total {n : ℕ} (ω : Fin n → Fin 6) : ℕ := ∑ i, face (ω i)

/-- 目の総和は，各目にその目が出た回数を掛けて足したもの。 -/
theorem total_eq_sum_count {n : ℕ} (ω : Fin n → Fin 6) :
    total ω = ∑ v, face v * #{i | ω i = v} := by
  rw [total, ← sum_fiberwise univ ω (fun i ↦ face (ω i))]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_congr rfl (fun i hi ↦ by rw [(mem_filter.1 hi).2]), sum_const, smul_eq_mul, mul_comm]

/-- 各目が出た回数の合計は投げた回数 n。 -/
theorem sum_count {n : ℕ} (ω : Fin n → Fin 6) : ∑ v, #{i | ω i = v} = n := by
  rw [← card_eq_sum_card_fiberwise (fun i _ ↦ mem_coe.2 (mem_univ (ω i))), card_univ,
    Fintype.card_fin]

/-- 総和が s となる目の出方の数：総和が s となる目の組（各目の出る回数 c の組）を C に挙げ尽くせば，
その数は C の各組の並べ方 n! / ∏ (c v)! の和。c v は目 v + 1 の出る回数で，たとえば目の組
{3, 6, 6, 6} は `![0, 0, 1, 0, 0, 3]` で表す。 -/
theorem card_total_eq {n s : ℕ} (C : Finset (Fin 6 → ℕ))
    (hC : ∀ c : Fin 6 → ℕ, ∑ v, c v = n → (∑ v, face v * c v = s ↔ c ∈ C))
    (hC' : ∀ c ∈ C, ∑ v, c v = n) :
    #{ω : Fin n → Fin 6 | total ω = s} = ∑ c ∈ C, Nat.multinomial univ c := by
  rw [card_eq_sum_card_fiberwise (f := fun ω v ↦ #{i | ω i = v}) (t := C)]
  · refine sum_congr rfl fun c hc ↦ ?_
    rw [filter_filter]
    convert NyushiMath.card_eq_multinomial n c (hC' c hc) using 2
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩ v
      exact congrFun h v
    · intro h
      have h' : (fun v ↦ #{i | ω i = v}) = c := funext h
      refine ⟨?_, h'⟩
      simp only [total_eq_sum_count, h]
      exact (hC c (hC' c hc)).2 hc
  · intro ω hω
    have hω := (mem_filter.1 (mem_coe.1 hω)).2
    rw [total_eq_sum_count] at hω
    exact mem_coe.2 ((hC _ (sum_count ω)).1 hω)

/-! ### (1) -/

/-- 4 回投げたときの目の総和の最大値は 24。 -/
theorem total_le_24 (ω : Fin 4 → Fin 6) : total ω ≤ 24 := by
  calc total ω ≤ ∑ _i : Fin 4, 6 := sum_le_sum fun i _ ↦ by
        have := (ω i).isLt
        unfold face
        omega
    _ = 24 := by simp

/-- [1] 総和が 21 となるのは {3, 6, 6, 6}，{4, 5, 6, 6}，{5, 5, 5, 6} のときで，並べ方はそれぞれ
₄C₁ = 4，₄P₂ = 12，₄C₁ = 4 通りだから，全部で 20 通り。 -/
theorem card_total_eq_21 : #{ω : Fin 4 → Fin 6 | total ω = 21} = 20 := by
  rw [card_total_eq {![0, 0, 1, 0, 0, 3], ![0, 0, 0, 1, 1, 2], ![0, 0, 0, 0, 3, 1]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_insert, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true,
      mem_singleton]
    constructor
    · intro h
      have : c 0 = 0 := by omega
      have : c 1 = 0 := by omega
      have : c 2 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      interval_cases c 2 <;> interval_cases c 3 <;> omega
    · omega
  · decide

/-- [2] 総和が 22 となるのは {4, 6, 6, 6}，{5, 5, 6, 6} のときで，並べ方はそれぞれ ₄C₁ = 4，
₄C₂ = 6 通りだから，全部で 10 通り。 -/
theorem card_total_eq_22 : #{ω : Fin 4 → Fin 6 | total ω = 22} = 10 := by
  rw [card_total_eq {![0, 0, 0, 1, 0, 3], ![0, 0, 0, 0, 2, 2]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_insert, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true,
      mem_singleton]
    constructor
    · intro h
      have : c 0 = 0 := by omega
      have : c 1 = 0 := by omega
      have : c 2 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      interval_cases c 2 <;> interval_cases c 3 <;> omega
    · omega
  · decide

/-- [3] 総和が 23 となるのは {5, 6, 6, 6} のときで，並べ方は ₄C₁ = 4 通り。 -/
theorem card_total_eq_23 : #{ω : Fin 4 → Fin 6 | total ω = 23} = 4 := by
  rw [card_total_eq {![0, 0, 0, 0, 1, 3]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_singleton, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      have : c 0 = 0 := by omega
      have : c 1 = 0 := by omega
      have : c 2 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      interval_cases c 2 <;> interval_cases c 3 <;> omega
    · omega
  · decide

/-- [4] 総和が 24 となるのは {6, 6, 6, 6} のときで，並べ方は 1 通り。 -/
theorem card_total_eq_24 : #{ω : Fin 4 → Fin 6 | total ω = 24} = 1 := by
  rw [card_total_eq {![0, 0, 0, 0, 0, 4]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_singleton, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      have : c 0 = 0 := by omega
      have : c 1 = 0 := by omega
      have : c 2 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      interval_cases c 2 <;> interval_cases c 3 <;> omega
    · omega
  · decide

/-- 総和が 21 以上となる目の出方は，[1]〜[4] より 20 + 10 + 4 + 1 = 35 通り。 -/
theorem card_total_ge_21 : #{ω : Fin 4 → Fin 6 | 21 ≤ total ω} = 35 := by
  rw [card_eq_sum_card_fiberwise (f := total) (t := {21, 22, 23, 24})]
  · rw [sum_congr rfl (g := fun s ↦ #{ω : Fin 4 → Fin 6 | total ω = s}) fun s hs ↦ ?_]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
        card_total_eq_21, card_total_eq_22, card_total_eq_23, card_total_eq_24]
      rfl
    · rw [filter_filter]
      refine congrArg card (filter_congr fun ω _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩)
      simp only [mem_insert, mem_singleton] at hs
      omega
  · intro ω hω
    have h₁ := (mem_filter.1 (mem_coe.1 hω)).2
    have h₂ := total_le_24 ω
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- (1) 1 個のさいころを 4 回投げるとき，出る目の総和が 21 以上になる確率は 35/1296。 -/
theorem part1 : prob 4 (fun ω ↦ 21 ≤ total ω) = 35 / 1296 := by
  rw [prob, card_total_ge_21]
  norm_num

/-! ### (2) -/

/-- 5 回投げたときの目の総和の最小値は 5。 -/
theorem five_le_total (ω : Fin 5 → Fin 6) : 5 ≤ total ω := by
  calc 5 = ∑ _i : Fin 5, 1 := by simp
    _ ≤ total ω := sum_le_sum fun i _ ↦ by unfold face; omega

/-- [1] 総和が 5 となるのは {1, 1, 1, 1, 1} のときで，並べ方は 1 通り。 -/
theorem card_total_eq_5 : #{ω : Fin 5 → Fin 6 | total ω = 5} = 1 := by
  rw [card_total_eq {![5, 0, 0, 0, 0, 0]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_singleton, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      have : c 5 = 0 := by omega
      have : c 4 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      have : c 2 ≤ 2 := by omega
      interval_cases c 4 <;> interval_cases c 3 <;> interval_cases c 2 <;> omega
    · omega
  · decide

/-- [2] 総和が 6 となるのは {1, 1, 1, 1, 2} のときで，並べ方は ₅C₁ = 5 通り。 -/
theorem card_total_eq_6 : #{ω : Fin 5 → Fin 6 | total ω = 6} = 5 := by
  rw [card_total_eq {![4, 1, 0, 0, 0, 0]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_singleton, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      have : c 5 = 0 := by omega
      have : c 4 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      have : c 2 ≤ 2 := by omega
      interval_cases c 4 <;> interval_cases c 3 <;> interval_cases c 2 <;> omega
    · omega
  · decide

/-- [3] 総和が 7 となるのは {1, 1, 1, 1, 3}，{1, 1, 1, 2, 2} のときで，並べ方はそれぞれ ₅C₁ = 5，
₅C₂ = 10 通りだから，全部で 15 通り。 -/
theorem card_total_eq_7 : #{ω : Fin 5 → Fin 6 | total ω = 7} = 15 := by
  rw [card_total_eq {![4, 0, 1, 0, 0, 0], ![3, 2, 0, 0, 0, 0]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_insert, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true,
      mem_singleton]
    constructor
    · intro h
      have : c 5 = 0 := by omega
      have : c 4 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      have : c 2 ≤ 2 := by omega
      interval_cases c 4 <;> interval_cases c 3 <;> interval_cases c 2 <;> omega
    · omega
  · decide

/-- [4] 総和が 8 となるのは {1, 1, 1, 1, 4}，{1, 1, 1, 2, 3}，{1, 1, 2, 2, 2} のときで，並べ方は
それぞれ ₅C₁ = 5，₅P₂ = 20，₅C₂ = 10 通りだから，全部で 35 通り。 -/
theorem card_total_eq_8 : #{ω : Fin 5 → Fin 6 | total ω = 8} = 35 := by
  rw [card_total_eq {![4, 0, 0, 1, 0, 0], ![3, 1, 1, 0, 0, 0], ![2, 3, 0, 0, 0, 0]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_insert, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true,
      mem_singleton]
    constructor
    · intro h
      have : c 5 = 0 := by omega
      have : c 4 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      have : c 2 ≤ 2 := by omega
      interval_cases c 4 <;> interval_cases c 3 <;> interval_cases c 2 <;> omega
    · omega
  · decide

/-- [5] 総和が 9 となるのは {1, 1, 1, 1, 5}，{1, 1, 1, 2, 4}，{1, 1, 1, 3, 3}，{1, 1, 2, 2, 3}，
{1, 2, 2, 2, 2} のときで，並べ方はそれぞれ ₅C₁ = 5，₅P₂ = 20，₅C₂ = 10，₅C₁ · ₄C₂ = 30，
₅C₁ = 5 通りだから，全部で 70 通り。 -/
theorem card_total_eq_9 : #{ω : Fin 5 → Fin 6 | total ω = 9} = 70 := by
  rw [card_total_eq {![4, 0, 0, 0, 1, 0], ![3, 1, 0, 1, 0, 0], ![3, 0, 2, 0, 0, 0],
    ![2, 2, 1, 0, 0, 0], ![1, 4, 0, 0, 0, 0]}]
  · decide
  · intro c hc
    simp only [Fin.sum_univ_six, face] at hc ⊢
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Nat.one_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.mod_succ, Nat.succ_eq_add_one, mem_insert, funext_iff,
      Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val_fin_one, IsEmpty.forall_iff, and_true,
      mem_singleton]
    constructor
    · intro h
      have : c 5 = 0 := by omega
      have : c 4 ≤ 1 := by omega
      have : c 3 ≤ 1 := by omega
      have : c 2 ≤ 2 := by omega
      interval_cases c 4 <;> interval_cases c 3 <;> interval_cases c 2 <;> omega
    · omega
  · decide

/-- 余事象（総和が 9 以下）となる目の出方は，[1]〜[5] より 1 + 5 + 15 + 35 + 70 = 126 通り。 -/
theorem card_total_le_9 : #{ω : Fin 5 → Fin 6 | total ω ≤ 9} = 126 := by
  rw [card_eq_sum_card_fiberwise (f := total) (t := {5, 6, 7, 8, 9})]
  · rw [sum_congr rfl (g := fun s ↦ #{ω : Fin 5 → Fin 6 | total ω = s}) fun s hs ↦ ?_]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
        sum_insert (by decide), sum_singleton, card_total_eq_5, card_total_eq_6, card_total_eq_7,
        card_total_eq_8, card_total_eq_9]
      rfl
    · rw [filter_filter]
      refine congrArg card (filter_congr fun ω _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩)
      simp only [mem_insert, mem_singleton] at hs
      omega
  · intro ω hω
    have h₁ := (mem_filter.1 (mem_coe.1 hω)).2
    have h₂ := five_le_total ω
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- 余事象の確率：総和が 10 以上になる確率は，1 から総和が 9 以下になる確率を引いたもの。 -/
theorem prob_ge_10 :
    prob 5 (fun ω ↦ 10 ≤ total ω) = 1 - #{ω : Fin 5 → Fin 6 | total ω ≤ 9} / 6 ^ 5 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5 → Fin 6)))
    (fun ω ↦ 10 ≤ total ω)
  have h' : #{ω : Fin 5 → Fin 6 | ¬10 ≤ total ω} = #{ω : Fin 5 → Fin 6 | total ω ≤ 9} :=
    congrArg card (filter_congr fun ω _ ↦ by omega)
  rw [h', card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  rw [prob, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, h]
  norm_num

/-- (2) 1 個のさいころを 5 回投げるとき，出る目の総和が 10 以上になる確率は 425/432。 -/
theorem part2 : prob 5 (fun ω ↦ 10 ≤ total ω) = 425 / 432 := by
  rw [prob_ge_10, card_total_le_9]
  norm_num

namespace Alt.Multichoose

/-- 重複組合せ：0 以上 5 以下の整数 y₁, …, y_k で y₁ + … + y_k ≤ r（r ≤ 5）となる組の数は，
y_{k+1} = r - (y₁ + … + y_k) を加えた y₁ + … + y_{k+1} = r の 0 以上の整数解の数
ₖ₊₁Hᵣ = ₖ₊ᵣCᵣ に等しい（r ≤ 5 なので，各 y_i ≤ 5 は自動的に満たされる）。 -/
theorem card_sum_le {k r : ℕ} (hr : r ≤ 5) :
    #{y : Fin k → Fin 6 | ∑ i, (y i : ℕ) ≤ r} = (k + r).choose r := by
  have hle (P : {P : Fin (k + 1) → ℕ // ∑ i, P i = r}) :
      ∑ i : Fin k, P.val i.castSucc + P.val (Fin.last k) = r := by
    rw [← Fin.sum_univ_castSucc]
    exact P.property
  let e : {y : Fin k → Fin 6 // ∑ i, (y i : ℕ) ≤ r} ≃ {P : Fin (k + 1) → ℕ // ∑ i, P i = r} :=
    { toFun y := ⟨Fin.snoc (fun i ↦ (y.val i : ℕ)) (r - ∑ i, (y.val i : ℕ)), by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have := y.property
        omega⟩
      invFun P := ⟨fun i ↦ ⟨P.val i.castSucc, by
          have := single_le_sum (f := fun j ↦ P.val (Fin.castSucc j)) (fun _ _ ↦ Nat.zero_le _)
            (mem_univ i)
          have := hle P
          omega⟩, by
        simp only
        have := hle P
        omega⟩
      left_inv y := by
        ext i
        simp
      right_inv P := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]
          have := hle P
          omega
        · simp }
  rw [← Fintype.card_subtype, Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype _ _).symm),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- (1) y_i = 6 - x_i と置き換えると，x₁ + … + x₄ ≥ 21 は y₁ + … + y₄ ≤ 3（0 ≤ y_i ≤ 5）になる。 -/
theorem card_total_ge_21_eq :
    #{ω : Fin 4 → Fin 6 | 21 ≤ total ω} = #{y : Fin 4 → Fin 6 | ∑ i, (y i : ℕ) ≤ 3} := by
  refine card_nbij' (fun ω ↦ Fin.rev ∘ ω) (fun y ↦ Fin.rev ∘ y) (fun ω hω ↦ ?_) (fun y hy ↦ ?_)
    (fun ω _ ↦ by ext i; simp) (fun y _ ↦ by ext i; simp)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, total, face,
      Fin.sum_univ_four, Function.comp_apply, Fin.val_rev] at hω ⊢
    have := (ω 0).isLt; have := (ω 1).isLt; have := (ω 2).isLt; have := (ω 3).isLt
    omega
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, total, face,
      Fin.sum_univ_four, Function.comp_apply, Fin.val_rev] at hy ⊢
    have := (y 0).isLt; have := (y 1).isLt; have := (y 2).isLt; have := (y 3).isLt
    omega

/-- (1) 別解（重複組合せ）：y_i = 6 - x_i と置き換えると，y₁ + … + y₄ ≤ 3 となる 0 以上の整数の組は
₅H₃ = ₇C₃ = 35 通りだから，確率は 35/1296。 -/
theorem part1 : prob 4 (fun ω ↦ 21 ≤ total ω) = 35 / 1296 := by
  rw [prob, card_total_ge_21_eq, card_sum_le (by norm_num)]
  norm_num [Nat.choose]

/-- (2) y_i = x_i - 1 と置き換えると，x₁ + … + x₅ ≤ 9 は y₁ + … + y₅ ≤ 4（0 ≤ y_i ≤ 5）になる。 -/
theorem card_total_le_9_eq :
    #{ω : Fin 5 → Fin 6 | total ω ≤ 9} = #{y : Fin 5 → Fin 6 | ∑ i, (y i : ℕ) ≤ 4} := by
  refine congrArg card (filter_congr fun ω _ ↦ ?_)
  simp only [total, face, Fin.sum_univ_five]
  omega

/-- (2) 別解（重複組合せ）：余事象について y_i = x_i - 1 と置き換えると，y₁ + … + y₅ ≤ 4 となる
0 以上の整数の組は ₆H₄ = ₉C₄ = 126 通りだから，確率は 1 - 126/6⁵ = 425/432。 -/
theorem part2 : prob 5 (fun ω ↦ 10 ≤ total ω) = 425 / 432 := by
  rw [prob_ge_10, card_total_le_9_eq, card_sum_le (by norm_num)]
  norm_num [Nat.choose]

end Alt.Multichoose

end NyushiMath.Chiba.Y2025.General.Problem02
