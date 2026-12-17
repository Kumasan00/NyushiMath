module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 千葉大学 2025年度入試 文理共通 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem05

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 出た目 d に応じて点 P を動かす量：1 または 2 なら x 軸方向に +1，3 または 4 なら y 軸方向に
+1，5 または 6 なら y 軸方向に -1。 -/
def step (d : Fin 6) : ℤ × ℤ :=
  if face d = 1 ∨ face d = 2 then (1, 0)
  else if face d = 3 ∨ face d = 4 then (0, 1)
  else (0, -1)

/-- 出た目の列が ω のとき，k 回目の試行直後の点 P の座標 (x_k, y_k)：原点から，最初の k 回に
動かした量の和。 -/
def pos {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) : ℤ × ℤ :=
  ∑ i : Fin n with i.val < k, step (ω i)

/-- 事象 E の確率：試行を n 回行った結果の 6ⁿ 通りの目の列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- 出た目 1, 2 を A，3, 4 を B，5, 6 を C と分け，それぞれ 0, 1, 2 で表す。点 P を動かす量は
これだけで決まり，A なら x 軸方向に +1，B なら y 軸方向に +1，C なら y 軸方向に -1。 -/
theorem step_eq (d : Fin 6) :
    step d = ![(1, 0), (0, 1), (0, -1)] (![0, 0, 1, 1, 2, 2] d : Fin 3) := by
  revert d
  decide

/-- 目の列 ω のうち，A，B，C の列が s になるものは 2ⁿ 通り（A，B，C はどれも 2 つの目で
起こる）。 -/
theorem card_fiber {n : ℕ} (s : Fin n → Fin 3) :
    #{ω : Fin n → Fin 6 | (fun i ↦ (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3)) = s} = 2 ^ n := by
  have h : ({ω : Fin n → Fin 6 | (fun i ↦ (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3)) = s} :
      Finset _) = Fintype.piFinset fun i ↦ {d : Fin 6 | (![0, 0, 1, 1, 2, 2] d : Fin 3) = s i} := by
    ext ω
    simp [Fintype.mem_piFinset, funext_iff]
  have h2 : ∀ c : Fin 3, #{d : Fin 6 | (![0, 0, 1, 1, 2, 2] d : Fin 3) = c} = 2 := by decide
  rw [h, Fintype.card_piFinset]
  simp [h2]

/-- 各回に A，B，C はそれぞれ確率 1/3 で起こるから，A，B，C の列 s だけで決まる事象の確率は，
条件を満たす s の個数の (1/3)ⁿ 倍。 -/
theorem prob_eq {n : ℕ} (P : (Fin n → Fin 6) → Prop) [DecidablePred P]
    (E : (Fin n → Fin 3) → Prop) [DecidablePred E]
    (h : ∀ ω, P ω ↔ E fun i ↦ ![0, 0, 1, 1, 2, 2] (ω i)) :
    prob n P = #{s | E s} / 3 ^ n := by
  have hc : #{ω | P ω} = ∑ s with E s,
      #{ω : Fin n → Fin 6 | (fun i ↦ (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3)) = s} := by
    rw [card_eq_sum_card_fiberwise (f := fun ω i ↦ (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3))
      (t := {s | E s}) fun ω hω ↦ by simpa using (h ω).1 (by simpa using hω)]
    refine sum_congr rfl fun s hs ↦ congrArg card (ext fun ω ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    constructor
    · exact fun h' ↦ h'.2
    · rintro rfl
      exact ⟨(h ω).2 hs, rfl⟩
  rw [prob, hc, sum_congr rfl fun s _ ↦ card_fiber s, sum_const, smul_eq_mul]
  push_cast
  rw [show (6 : ℚ) ^ n = 3 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  field_simp

/-- A，B，C の回数の和は試行の回数 n。 -/
theorem card_add_card_add_card {n : ℕ} (s : Fin n → Fin 3) :
    #{i | s i = 0} + #{i | s i = 1} + #{i | s i = 2} = n := by
  have h := card_eq_sum_card_fiberwise (f := s) (s := univ) (t := univ) fun _ _ ↦
    mem_coe.2 (mem_univ _)
  rw [card_univ, Fintype.card_fin, Fin.sum_univ_three] at h
  simpa using h.symm

/-- n 回目の試行直後の点 P の座標は (A の回数, B の回数 - C の回数)。 -/
theorem pos_eq {n : ℕ} (ω : Fin n → Fin 6) :
    pos ω n = ((#{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 0} : ℤ),
      (#{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 1} : ℤ) -
        #{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 2}) := by
  have h : pos ω n = ∑ i, ![(1, 0), (0, 1), (0, -1)] (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) := by
    rw [pos, filter_true_of_mem fun i _ ↦ i.isLt]
    exact sum_congr rfl fun i _ ↦ step_eq (ω i)
  set c : Fin n → Fin 3 := fun i ↦ ![0, 0, 1, 1, 2, 2] (ω i)
  have e (a : Fin 3) : ∑ i with c i = a, ![((1 : ℤ), (0 : ℤ)), (0, 1), (0, -1)] (c i) =
      #{i | c i = a} • ![((1 : ℤ), (0 : ℤ)), (0, 1), (0, -1)] a := by
    rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2], sum_const]
  rw [h, ← sum_fiberwise univ c, Fin.sum_univ_three, e, e, e]
  ext <;> simp <;> ring

/-- k 回目の試行直後の y 座標は，最初の k 回の動きの y 成分（A は 0，B は +1，C は -1）の
和。 -/
theorem pos_snd {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) :
    (pos ω k).2 = ∑ i with i.val < k,
      (![0, 1, -1] : Fin 3 → ℤ) (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) := by
  rw [pos, Prod.snd_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  generalize ω i = d
  revert d
  decide

/-- x₆ = y₆ = 0 となるのは，A が一度も起こらず，B と C が 3 回ずつ起こるとき。 -/
theorem pos_eq_zero_iff (ω : Fin 6 → Fin 6) :
    (pos ω 6).1 = 0 ∧ (pos ω 6).2 = 0 ↔
      ∀ a, #{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = a} = ![0, 3, 3] a := by
  have ht := card_add_card_add_card fun i ↦ (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3)
  rw [pos_eq]
  constructor
  · rintro ⟨h₁, h₂⟩ a
    simp only at h₁ h₂
    have key : #{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 0} = 0 ∧
        #{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 1} = 3 ∧
        #{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 2} = 3 := by omega
    fin_cases a
    · exact key.1
    · exact key.2.1
    · exact key.2.2
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h₀ h₁ h₂
    simp [h₀, h₁, h₂]

/-- (1) x₆ = y₆ = 0 となる確率は 20/729。 -/
theorem part1 : prob 6 (fun ω ↦ (pos ω 6).1 = 0 ∧ (pos ω 6).2 = 0) = 20 / 729 := by
  -- B と C の起こる順番は ₆C₃ = 20 通り（同じものを含む順列）
  have h : #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![0, 3, 3] a} = 20 := by
    rw [show #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![0, 3, 3] a} =
        Nat.multinomial univ ![0, 3, 3] by
      convert NyushiMath.card_eq_multinomial (α := Fin 3) 6 ![0, 3, 3] (by decide)]
    simp [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]
  rw [prob_eq _ (fun s ↦ ∀ a, #{i | s i = a} = ![0, 3, 3] a) pos_eq_zero_iff, h]
  norm_num

/-- y₆ = 0 となるのは，B と C の起こる回数が等しいとき。 -/
theorem snd_pos_eq_zero_iff (ω : Fin 6 → Fin 6) :
    (pos ω 6).2 = 0 ↔ #{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 1} =
      #{i | (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 2} := by
  rw [pos_eq]
  simp only
  omega

/-- B と C の起こる回数が等しいのは，A，B，C の回数が (0, 3, 3)，(2, 2, 2)，(4, 1, 1)，
(6, 0, 0) のとき。 -/
theorem card_eq_sum :
    #{s : Fin 6 → Fin 3 | #{i | s i = 1} = #{i | s i = 2}} =
      ∑ k ∈ {![0, 3, 3], ![2, 2, 2], ![4, 1, 1], ![6, 0, 0]},
        #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = k a} := by
  rw [card_eq_sum_card_fiberwise (f := fun s a ↦ #{i | s i = a})
    (t := {![0, 3, 3], ![2, 2, 2], ![4, 1, 1], ![6, 0, 0]}) ?_]
  · refine sum_congr rfl fun k hk ↦ congrArg card (ext fun s ↦ ?_)
    simp only [mem_insert, mem_singleton] at hk
    simp only [mem_filter, mem_univ, true_and, funext_iff]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h 1, h 2]
      rcases hk with rfl | rfl | rfl | rfl <;> rfl
  · intro s hs
    have ht := card_add_card_add_card s
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs
    have hf : (fun a ↦ #{i | s i = a}) = ![#{i | s i = 0}, #{i | s i = 1}, #{i | s i = 1}] := by
      funext a
      fin_cases a
      · rfl
      · rfl
      · exact hs.symm
    rw [mem_coe]
    beta_reduce
    rw [hf]
    rw [← hs] at ht
    generalize #{i | s i = 0} = x at ht ⊢
    generalize #{i | s i = 1} = y at ht ⊢
    have : (x = 0 ∧ y = 3) ∨ (x = 2 ∧ y = 2) ∨ (x = 4 ∧ y = 1) ∨ (x = 6 ∧ y = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- (2) y₆ = 0 となる確率は 47/243。 -/
theorem part2 : prob 6 (fun ω ↦ (pos ω 6).2 = 0) = 47 / 243 := by
  -- (i) ₆C₃ = 20 通り，(ii) ₆C₂ × ₄C₂ = 90 通り，(iii) ₆C₄ × ₂C₁ = 30 通り，(iv) 1 通り
  -- （同じものを含む順列）
  have h₁ : #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![0, 3, 3] a} = 20 := by
    rw [show #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![0, 3, 3] a} =
        Nat.multinomial univ ![0, 3, 3] by
      convert NyushiMath.card_eq_multinomial (α := Fin 3) 6 ![0, 3, 3] (by decide)]
    simp [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]
  have h₂ : #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![2, 2, 2] a} = 90 := by
    rw [show #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![2, 2, 2] a} =
        Nat.multinomial univ ![2, 2, 2] by
      convert NyushiMath.card_eq_multinomial (α := Fin 3) 6 ![2, 2, 2] (by decide)]
    simp [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]
  have h₃ : #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![4, 1, 1] a} = 30 := by
    rw [show #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![4, 1, 1] a} =
        Nat.multinomial univ ![4, 1, 1] by
      convert NyushiMath.card_eq_multinomial (α := Fin 3) 6 ![4, 1, 1] (by decide)]
    simp [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]
  have h₄ : #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![6, 0, 0] a} = 1 := by
    rw [show #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![6, 0, 0] a} =
        Nat.multinomial univ ![6, 0, 0] by
      convert NyushiMath.card_eq_multinomial (α := Fin 3) 6 ![6, 0, 0] (by decide)]
    simp [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]
  rw [prob_eq _ (fun s ↦ #{i | s i = 1} = #{i | s i = 2}) snd_pos_eq_zero_iff, card_eq_sum,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    h₁, h₂, h₃, h₄]
  norm_num

/-- 動きの列 t の後に c を付け加えた列の，最初の m 回（m ≤ k）についての和は，t の最初の m 回に
ついての和。 -/
theorem sum_snoc_of_le {k m : ℕ} (hm : m ≤ k) (f : Fin 3 → ℤ) (t : Fin k → Fin 3) (c : Fin 3) :
    ∑ i : Fin (k + 1) with i.val < m, f (Fin.snoc (α := fun _ ↦ Fin 3) t c i) =
      ∑ i : Fin k with i.val < m, f (t i) := by
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
  rw [ite_eq_right_iff.2 fun h ↦ absurd h (by omega), add_zero]

/-- 動きの列 t の後に c を付け加えた列の全体の和は，t の全体の和に c の分を足したもの。 -/
theorem sum_snoc {k : ℕ} (f : Fin 3 → ℤ) (t : Fin k → Fin 3) (c : Fin 3) :
    ∑ i, f (Fin.snoc (α := fun _ ↦ Fin 3) t c i) = ∑ i, f (t i) + f c := by
  simp [Fin.sum_univ_castSucc]

/-- 0 回の試行では y₀ = 0 で，点 (0, 0) に至る動き方は 1 通り。 -/
theorem card_path_zero :
    #{s : Fin 0 → Fin 3 | (∀ m ∈ Icc (1 : ℕ) 0,
        0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
      ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0} = 1 := by
  rw [card_eq_one]
  refine ⟨finZeroElim, ext fun s ↦ ?_⟩
  simp [Subsingleton.elim s finZeroElim, eq_iff_true_of_subsingleton]

/-- y 座標が負の点に至る動き方はない（y₁, …, y_k ≥ 0 だから）。 -/
theorem card_path_neg (k : ℕ) {j : ℤ} (hj : j < 0) :
    #{s : Fin k → Fin 3 | (∀ m ∈ Icc (1 : ℕ) k,
        0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
      ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = j} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro s - ⟨h, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hj
  · have := h k (mem_Icc.2 ⟨hk, le_rfl⟩)
    rw [filter_true_of_mem fun i _ ↦ i.isLt] at this
    omega

/-- k 回の試行で y 座標が k より大きい点に至る動き方はない（1 回に y 座標は 1 までしか増えない）。 -/
theorem card_path_gt (k : ℕ) {j : ℤ} (hj : (k : ℤ) < j) :
    #{s : Fin k → Fin 3 | (∀ m ∈ Icc (1 : ℕ) k,
        0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
      ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = j} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro s - ⟨-, rfl⟩
  have : ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) ≤ ∑ _i : Fin k, 1 :=
    sum_le_sum fun i _ ↦ by generalize s i = c; revert c; decide
  simp at this
  omega

/-- 点 (k + 1, j)（j ≥ 0）に至る動き方の数は，点 (k, j)，(k, j - 1)，(k, j + 1) に至る動き方の数の
和（k + 1 回目の動きが A，B，C の場合）。 -/
theorem card_path_succ {n k : ℕ} (hn : n = k + 1) {j : ℤ} (hj : 0 ≤ j) :
    #{s : Fin n → Fin 3 | (∀ m ∈ Icc (1 : ℕ) n,
        0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
      ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = j} =
      #{s : Fin k → Fin 3 | (∀ m ∈ Icc (1 : ℕ) k,
          0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
        ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = j} +
      #{s : Fin k → Fin 3 | (∀ m ∈ Icc (1 : ℕ) k,
          0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
        ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = j - 1} +
      #{s : Fin k → Fin 3 | (∀ m ∈ Icc (1 : ℕ) k,
          0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
        ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = j + 1} := by
  subst hn
  set dy : Fin 3 → ℤ := ![0, 1, -1]
  have key (t : Fin k → Fin 3) (c : Fin 3) :
      ((∀ m ∈ Icc (1 : ℕ) (k + 1),
          0 ≤ ∑ i with i.val < m, dy (Fin.snoc (α := fun _ ↦ Fin 3) t c i)) ∧
        ∑ i, dy (Fin.snoc (α := fun _ ↦ Fin 3) t c i) = j) ↔
      (∀ m ∈ Icc (1 : ℕ) k, 0 ≤ ∑ i with i.val < m, dy (t i)) ∧ ∑ i, dy (t i) + dy c = j := by
    rw [sum_snoc]
    refine and_congr_left fun h ↦ ⟨fun h' m hm ↦ ?_, fun h' m hm ↦ ?_⟩
    · rw [mem_Icc] at hm
      have := h' m (mem_Icc.2 ⟨hm.1, by omega⟩)
      rwa [sum_snoc_of_le hm.2] at this
    · rw [mem_Icc] at hm
      rcases Nat.lt_or_ge m (k + 1) with hm' | hm'
      · rw [sum_snoc_of_le (by omega)]
        exact h' m (mem_Icc.2 ⟨hm.1, by omega⟩)
      · rw [filter_true_of_mem fun i _ ↦ by omega, sum_snoc, h]
        exact hj
  rw [card_filter, ← Fintype.sum_equiv (Fin.snocEquiv fun _ ↦ Fin 3) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fin.sum_univ_three, card_filter, card_filter, card_filter]
  simp only [Fin.snocEquiv_apply, key, show dy 0 = 0 from rfl, show dy 1 = 1 from rfl,
    show dy 2 = -1 from rfl, add_zero, ← eq_sub_iff_add_eq, sub_neg_eq_add]

/-- y₁, …, y₅ がすべて 0 以上で y₆ = 0 となるのは，動きの列 s で，y 成分の最初の m 回の和
（m = 1, …, 6）がすべて 0 以上で，全体の和が 0 となるとき。 -/
theorem part3_iff (ω : Fin 6 → Fin 6) :
    (∀ k ∈ Icc (1 : ℕ) 5, 0 ≤ (pos ω k).2) ∧ (pos ω 6).2 = 0 ↔
      (∀ m ∈ Icc (1 : ℕ) 6, 0 ≤ ∑ i with i.val < m,
        (![0, 1, -1] : Fin 3 → ℤ) (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3)) ∧
      ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) = 0 := by
  have h6 : (pos ω 6).2 = ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (![0, 0, 1, 1, 2, 2] (ω i) : Fin 3) := by
    rw [pos_snd, filter_true_of_mem fun i _ ↦ i.isLt]
  simp only [← pos_snd, ← h6]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨fun m hm ↦ ?_, h'⟩
    rcases Nat.lt_or_ge m 6 with hm' | hm'
    · exact h m (by simp at hm ⊢; omega)
    · rw [show m = 6 by simp at hm; omega, h']
  · rintro ⟨h, h'⟩
    exact ⟨fun m hm ↦ h m (by simp at hm ⊢; omega), h'⟩

/-- (3) y₁, …, y₅ がすべて 0 以上で，かつ y₆ = 0 となる確率は 17/243。 -/
theorem part3 :
    prob 6 (fun ω ↦ (∀ k ∈ Icc (1 : ℕ) 5, 0 ≤ (pos ω k).2) ∧ (pos ω 6).2 = 0) = 17 / 243 := by
  -- N k j：k 回後に点 (k, j) に至る動き方（y₁, …, y_k ≥ 0，y_k = j）の数
  let N : ℕ → ℤ → ℕ := fun k j ↦
    #{s : Fin k → Fin 3 | (∀ m ∈ Icc (1 : ℕ) k,
      0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
        ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = j}
  have hs (k : ℕ) (j : ℤ) (hj : 0 ≤ j) : N (k + 1) j = N k j + N k (j - 1) + N k (j + 1) :=
    card_path_succ rfl hj
  have h0 : N 0 0 = 1 := card_path_zero
  have hneg (k : ℕ) (j : ℤ) (hj : j < 0) : N k j = 0 := card_path_neg k hj
  have hgt (k : ℕ) (j : ℤ) (hj : (k : ℤ) < j) : N k j = 0 := card_path_gt k hj
  -- 各点に至る動き方の数を 1 回後から順に求める
  have h1₀ : N 1 0 = 1 := (hs 0 0 le_rfl).trans (by norm_num [h0, hneg, hgt])
  have h1₁ : N 1 1 = 1 := (hs 0 1 (by norm_num)).trans (by norm_num [h0, hneg, hgt])
  have h2₀ : N 2 0 = 2 := (hs 1 0 le_rfl).trans (by norm_num [h1₀, h1₁, hneg])
  have h2₁ : N 2 1 = 2 := (hs 1 1 (by norm_num)).trans (by norm_num [h1₀, h1₁, hgt])
  have h2₂ : N 2 2 = 1 := (hs 1 2 (by norm_num)).trans (by norm_num [h1₁, hgt])
  have h3₀ : N 3 0 = 4 := (hs 2 0 le_rfl).trans (by norm_num [h2₀, h2₁, hneg])
  have h3₁ : N 3 1 = 5 := (hs 2 1 (by norm_num)).trans (by norm_num [h2₀, h2₁, h2₂])
  have h3₂ : N 3 2 = 3 := (hs 2 2 (by norm_num)).trans (by norm_num [h2₁, h2₂, hgt])
  have h3₃ : N 3 3 = 1 := (hs 2 3 (by norm_num)).trans (by norm_num [h2₂, hgt])
  have h4₀ : N 4 0 = 9 := (hs 3 0 le_rfl).trans (by norm_num [h3₀, h3₁, hneg])
  have h4₁ : N 4 1 = 12 := (hs 3 1 (by norm_num)).trans (by norm_num [h3₀, h3₁, h3₂])
  have h4₂ : N 4 2 = 9 := (hs 3 2 (by norm_num)).trans (by norm_num [h3₁, h3₂, h3₃])
  have h5₀ : N 5 0 = 21 := (hs 4 0 le_rfl).trans (by norm_num [h4₀, h4₁, hneg])
  have h5₁ : N 5 1 = 30 := (hs 4 1 (by norm_num)).trans (by norm_num [h4₀, h4₁, h4₂])
  have h6₀ : N 6 0 = 51 := (hs 5 0 le_rfl).trans (by norm_num [h5₀, h5₁, hneg])
  -- 条件を満たす動き方は 51 通りで，それぞれの確率は (1/3)⁶
  rw [prob_eq _ (fun s ↦ (∀ m ∈ Icc (1 : ℕ) 6,
    0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
      ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0) part3_iff]
  change ((N 6 0 : ℕ) : ℚ) / 3 ^ 6 = 17 / 243
  rw [h6₀]
  norm_num

namespace Alt.GeneratingFunction

/-! y 座標の母関数：x の整数べきの多項式（ローラン多項式）で，x^m の係数を「y 座標が m である
確率」とする。`AddMonoidAlgebra.single m c` は c x^m を表す。 -/

open AddMonoidAlgebra

/-- 1 回の試行の y 座標の母関数は (1/3)x + (1/3)x^(-1) + 1/3。 -/
theorem sum_single_step :
    ∑ d : Fin 6, (single (step d).2 (1 / 6) : AddMonoidAlgebra ℚ ℤ) =
      single 1 (1 / 3) + single (-1) (1 / 3) + single 0 (1 / 3) := by
  have h : (step 0).2 = 0 ∧ (step 1).2 = 0 ∧ (step 2).2 = 1 ∧ (step 3).2 = 1 ∧
      (step 4).2 = -1 ∧ (step 5).2 = -1 := by decide
  rw [Fin.sum_univ_six, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
    show (1 / 3 : ℚ) = 1 / 6 + 1 / 6 by norm_num, single_add, single_add, single_add]
  abel

/-- n 回の試行の y 座標の母関数は 1 回の母関数の n 乗で，その x^m の係数は y_n = m となる目の
列の確率の和。 -/
theorem pow_sum_single_step (n : ℕ) :
    (∑ d : Fin 6, (single (step d).2 (1 / 6) : AddMonoidAlgebra ℚ ℤ)) ^ n =
      ∑ ω : Fin n → Fin 6, single (pos ω n).2 ((1 / 6) ^ n) := by
  rw [Fintype.sum_pow]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [prod_single, pos, filter_true_of_mem fun i _ ↦ i.isLt, Prod.snd_sum, prod_const, card_univ,
    Fintype.card_fin]

/-- y_n = 0 となる確率は ((1/3)x + (1/3)x^(-1) + 1/3)^n の定数項。 -/
theorem prob_eq_coeff (n : ℕ) :
    prob n (fun ω ↦ (pos ω n).2 = 0) =
      ((single 1 (1 / 3) + single (-1) (1 / 3) + single 0 (1 / 3) :
        AddMonoidAlgebra ℚ ℤ) ^ n).coeff 0 := by
  rw [← sum_single_step, pow_sum_single_step, coeff_sum, sum_apply]
  simp only [coeff_single, Finsupp.single_apply, eq_comm (a := (0 : ℤ))]
  rw [← sum_filter, sum_const, nsmul_eq_mul, prob, div_eq_mul_inv, one_div, inv_pow]

/-- 二項定理を 2 回使うと，((1/3)x + (1/3)x^(-1) + 1/3)^n の定数項は，x と x^(-1) をあわせて
m 個，そのうち x を l 個（2l = m）選ぶ場合についての nCm mCl (1/3)^n の和。 -/
theorem coeff_pow (n : ℕ) :
    ((single 1 (1 / 3) + single (-1) (1 / 3) + single 0 (1 / 3) :
        AddMonoidAlgebra ℚ ℤ) ^ n).coeff 0 =
      ∑ m ∈ range (n + 1), ∑ l ∈ range (m + 1) with 2 * l = m,
        (n.choose m : ℚ) * m.choose l * (1 / 3) ^ n := by
  rw [add_pow, coeff_sum, sum_apply]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm := mem_range.1 hm
  rw [add_pow, sum_mul, sum_mul, coeff_sum, sum_apply, sum_filter]
  refine sum_congr rfl fun l hl ↦ ?_
  have hl := mem_range.1 hl
  rw [single_pow, single_pow, single_pow, single_mul_single, natCast_def, single_mul_single,
    single_mul_single, natCast_def, single_mul_single, coeff_single, Finsupp.single_apply]
  have hp : (1 / 3 : ℚ) ^ l * (1 / 3) ^ (m - l) * (1 / 3) ^ (n - m) = (1 / 3) ^ n := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hc : (0 : ℤ) = l • 1 + (m - l) • -1 + 0 + (n - m) • 0 + 0 ↔ 2 * l = m := by
    simp only [nsmul_eq_mul, mul_one, mul_neg, mul_zero, add_zero, Nat.cast_sub (by omega : l ≤ m)]
    omega
  rw [if_congr hc rfl rfl, ← hp]
  split_ifs
  · ring
  · rfl

/-- (2) 別解（母関数）：y₆ = 0 となる確率は ((1/3)x + (1/3)x^(-1) + 1/3)^6 の定数項で，47/243。 -/
theorem part2 : prob 6 (fun ω ↦ (pos ω 6).2 = 0) = 47 / 243 := by
  rw [prob_eq_coeff, coeff_pow]
  simp [sum_range_succ, sum_filter, Nat.choose]
  norm_num

end Alt.GeneratingFunction

namespace Alt.Reflection

/-- B の回数を b，C の回数を c とすると，動きの y 成分の和は b - c。 -/
theorem sum_dy_eq {n : ℕ} (s : Fin n → Fin 3) :
    ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = (#{i | s i = 1} : ℤ) - #{i | s i = 2} := by
  have e (a : Fin 3) : ∑ i with s i = a, (![0, 1, -1] : Fin 3 → ℤ) (s i) =
      #{i | s i = a} • (![0, 1, -1] : Fin 3 → ℤ) a := by
    rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.1 hi).2], sum_const]
  rw [← sum_fiberwise univ s, Fin.sum_univ_three, e, e, e]
  simp
  ring

/-- y₆ = 0 となる動きの列は 141 通り（(2) の確率 47/243 = 141/729 から）。 -/
theorem card_sum_eq_zero :
    #{s : Fin 6 → Fin 3 | ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0} = 141 := by
  have h := part2
  rw [prob_eq _ (fun s ↦ ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0) fun ω ↦ by
    rw [pos_snd, filter_true_of_mem fun i _ ↦ i.isLt]] at h
  have : (#{s : Fin 6 → Fin 3 | ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0} : ℚ) = 141 := by
    rw [div_eq_iff (by norm_num)] at h
    rw [h]
    norm_num
  exact_mod_cast this

/-- y₆ = -2 となる動きの列は，A，B，C の回数が (4, 0, 2)，(2, 1, 3)，(0, 2, 4) の場合で，
₆C₂ + 6!/(2! 1! 3!) + ₆C₂ = 15 + 60 + 15 = 90 通り。 -/
theorem card_sum_eq_neg_two :
    #{s : Fin 6 → Fin 3 | ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = -2} = 90 := by
  have h : #{s : Fin 6 → Fin 3 | ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = -2} =
      ∑ k ∈ {![4, 0, 2], ![2, 1, 3], ![0, 2, 4]},
        #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = k a} := by
    rw [card_eq_sum_card_fiberwise (f := fun s a ↦ #{i | s i = a})
      (t := {![4, 0, 2], ![2, 1, 3], ![0, 2, 4]}) ?_]
    · refine sum_congr rfl fun k hk ↦ congrArg card (ext fun s ↦ ?_)
      simp only [mem_insert, mem_singleton] at hk
      simp only [mem_filter, mem_univ, true_and, funext_iff, sum_dy_eq]
      constructor
      · exact fun h ↦ h.2
      · intro h
        refine ⟨?_, h⟩
        rw [h 1, h 2]
        rcases hk with rfl | rfl | rfl <;> rfl
    · intro s hs
      have ht := card_add_card_add_card s
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, sum_dy_eq] at hs
      have hf : (fun a ↦ #{i | s i = a}) =
          ![#{i | s i = 0}, #{i | s i = 1}, #{i | s i = 1} + 2] := by
        funext a
        fin_cases a
        · rfl
        · rfl
        · change #{i | s i = 2} = #{i | s i = 1} + 2
          omega
      rw [mem_coe]
      beta_reduce
      rw [hf]
      have hs' : #{i | s i = 2} = #{i | s i = 1} + 2 := by omega
      rw [hs'] at ht
      generalize #{i | s i = 0} = x at ht ⊢
      generalize #{i | s i = 1} = y at ht ⊢
      have : (x = 4 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 0 ∧ y = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h₁ : #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![4, 0, 2] a} = 15 := by
    rw [show #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![4, 0, 2] a} =
        Nat.multinomial univ ![4, 0, 2] by
      convert NyushiMath.card_eq_multinomial (α := Fin 3) 6 ![4, 0, 2] (by decide)]
    simp [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]
  have h₂ : #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![2, 1, 3] a} = 60 := by
    rw [show #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![2, 1, 3] a} =
        Nat.multinomial univ ![2, 1, 3] by
      convert NyushiMath.card_eq_multinomial (α := Fin 3) 6 ![2, 1, 3] (by decide)]
    simp [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]
  have h₃ : #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![0, 2, 4] a} = 15 := by
    rw [show #{s : Fin 6 → Fin 3 | ∀ a, #{i | s i = a} = ![0, 2, 4] a} =
        Nat.multinomial univ ![0, 2, 4] by
      convert NyushiMath.card_eq_multinomial (α := Fin 3) 6 ![0, 2, 4] (by decide)]
    simp [Nat.multinomial, Fin.sum_univ_three, Fin.prod_univ_three, Nat.factorial]
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton, h₁, h₂, h₃]
  norm_num

/-- m < n のとき，最初の m + 1 回の y 成分の和は，最初の m 回の和に m + 1 回目の y 成分を足した
もの。 -/
theorem sum_lt_succ {n m : ℕ} (h : m < n) (s : Fin n → Fin 3) :
    ∑ i with i.val < m + 1, (![0, 1, -1] : Fin 3 → ℤ) (s i) =
      ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i) +
        (![0, 1, -1] : Fin 3 → ℤ) (s ⟨m, h⟩) := by
  have : univ.filter (fun i : Fin n ↦ i.val < m + 1) =
      insert ⟨m, h⟩ (univ.filter fun i : Fin n ↦ i.val < m) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]

/-- y 座標は 1 回に 1 までしか変わらないから，y 座標が負になるならば，それまでに y 座標が -1 に
なっている。 -/
theorem exists_eq_neg_one {n : ℕ} (s : Fin n → Fin 3) {m : ℕ}
    (hm : ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i) < 0) :
    ∃ m' ≤ m, ∑ i with i.val < m', (![0, 1, -1] : Fin 3 → ℤ) (s i) = -1 := by
  induction m with
  | zero => simp at hm
  | succ m ih =>
    rcases Nat.lt_or_ge m n with h | h
    · rw [sum_lt_succ h] at hm
      by_cases h' : ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i) < 0
      · obtain ⟨m', hm', e⟩ := ih h'
        exact ⟨m', by omega, e⟩
      · refine ⟨m + 1, le_rfl, ?_⟩
        rw [sum_lt_succ h]
        have : (![0, 1, -1] : Fin 3 → ℤ) (s ⟨m, h⟩) = 0 ∨ (![0, 1, -1] : Fin 3 → ℤ) (s ⟨m, h⟩) = 1 ∨
            (![0, 1, -1] : Fin 3 → ℤ) (s ⟨m, h⟩) = -1 := by
          generalize s ⟨m, h⟩ = c
          revert c
          decide
        omega
    · have e : univ.filter (fun i : Fin n ↦ i.val < m + 1) =
          univ.filter fun i : Fin n ↦ i.val < m := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [e] at hm
      obtain ⟨m', hm', e'⟩ := ih hm
      exact ⟨m', by omega, e'⟩

/-- 初めて y 座標が -1 になった後の B と C を入れ替えた列の最初の m 回の y 成分の和は，それまでに
y 座標が -1 になっていれば -2 - (元の列の和)，なっていなければ元の列の和。 -/
theorem sum_reflect {n : ℕ} (s : Fin n → Fin 3) {m : ℕ} (hm : m ≤ n) :
    ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ)
        (if ∃ k ≤ i.val, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 then
          (![0, 2, 1] : Fin 3 → Fin 3) (s i) else s i) =
      if ∃ k ≤ m, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 then
        -2 - ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)
      else ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i) := by
  induction m with
  | zero =>
    have : ¬∃ k ≤ 0, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 := by
      rintro ⟨k, hk, e⟩
      obtain rfl : k = 0 := by omega
      simp at e
    rw [ite_eq_right this]
    simp
  | succ m ih =>
    have h : m < n := by omega
    have hflip (c : Fin 3) :
        (![0, 1, -1] : Fin 3 → ℤ) ((![0, 2, 1] : Fin 3 → Fin 3) c) =
          -(![0, 1, -1] : Fin 3 → ℤ) c := by
      revert c
      decide
    rw [sum_lt_succ h, sum_lt_succ h, ih (by omega)]
    simp only
    by_cases hit : ∃ k ≤ m, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1
    · rw [ite_eq_left hit, ite_eq_left hit, ite_eq_left (hit.imp fun k hk ↦ ⟨by omega, hk.2⟩),
        hflip]
      ring
    · rw [ite_eq_right hit, ite_eq_right hit]
      by_cases hit' : ∃ k ≤ m + 1, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1
      · rw [ite_eq_left hit']
        obtain ⟨k, hk, e⟩ := hit'
        obtain rfl : k = m + 1 := by
          by_contra hk'
          exact hit ⟨k, by omega, e⟩
        rw [sum_lt_succ h] at e
        rw [e]
        ring
      · rw [ite_eq_right hit']

/-- 反射原理：y₆ = 0 で，途中で y 座標が負になる動きの列は，初めて y 座標が -1 になった後の B と
C を入れ替えると，y₆ = -2 となる動きの列と 1 対 1 に対応する。 -/
theorem card_reflect :
    #{s : Fin 6 → Fin 3 | ¬(∀ m ∈ Icc (1 : ℕ) 6,
        0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
      ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0} =
      #{s : Fin 6 → Fin 3 | ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = -2} := by
  -- φ：初めて y 座標が -1 になった後の B と C を入れ替える
  let φ : (Fin 6 → Fin 3) → Fin 6 → Fin 3 := fun s i ↦
    if ∃ k ≤ i.val, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 then
      (![0, 2, 1] : Fin 3 → Fin 3) (s i) else s i
  have hY (s : Fin 6 → Fin 3) {m : ℕ} (hm : m ≤ 6) :
      ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (φ s i) =
        if ∃ k ≤ m, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 then
          -2 - ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)
        else ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i) :=
    sum_reflect s hm
  -- φ で y 座標が -1 になる時刻は変わらない
  have hhit (s : Fin 6 → Fin 3) {m : ℕ} (hm : m ≤ 6) :
      (∃ k ≤ m, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (φ s j) = -1) ↔
        ∃ k ≤ m, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 := by
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    rw [hY s (by omega)]
    split_ifs <;> omega
  -- φ を 2 回行うと元にもどる
  have hinv (s : Fin 6 → Fin 3) : φ (φ s) = s := by
    funext i
    have hflip : (![0, 2, 1] : Fin 3 → Fin 3) ((![0, 2, 1] : Fin 3 → Fin 3) (s i)) = s i := by
      generalize s i = c
      revert c
      decide
    by_cases hit : ∃ k ≤ i.val, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1
    · change (if ∃ k ≤ i.val, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (φ s j) = -1 then
        (![0, 2, 1] : Fin 3 → Fin 3) (φ s i) else φ s i) = s i
      rw [ite_eq_left ((hhit s i.isLt.le).2 hit)]
      change (![0, 2, 1] : Fin 3 → Fin 3) (if ∃ k ≤ i.val,
        ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 then
          (![0, 2, 1] : Fin 3 → Fin 3) (s i) else s i) = s i
      rw [ite_eq_left hit, hflip]
    · change (if ∃ k ≤ i.val, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (φ s j) = -1 then
        (![0, 2, 1] : Fin 3 → Fin 3) (φ s i) else φ s i) = s i
      rw [ite_eq_right fun h ↦ hit ((hhit s i.isLt.le).1 h)]
      change (if ∃ k ≤ i.val,
        ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 then
          (![0, 2, 1] : Fin 3 → Fin 3) (s i) else s i) = s i
      rw [ite_eq_right hit]
  have htot (s : Fin 6 → Fin 3) : ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) =
      ∑ i with i.val < 6, (![0, 1, -1] : Fin 3 → ℤ) (s i) := by
    rw [filter_true_of_mem fun i _ ↦ i.isLt]
  refine card_nbij' φ φ (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun s _ ↦ hinv s) (fun s _ ↦ hinv s)
  · -- 途中で y 座標が負になり y₆ = 0 となる列は，φ で y₆ = -2 となる列に移る
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_forall, not_le] at hs ⊢
    obtain ⟨⟨m, hm, hneg⟩, h0⟩ := hs
    have hit := exists_eq_neg_one s hneg
    have hit6 : ∃ k ≤ 6, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 :=
      hit.imp fun k hk ↦ ⟨by simp at hm; omega, hk.2⟩
    rw [htot, hY s le_rfl, ite_eq_left hit6, ← htot, h0]
    norm_num
  · -- y₆ = -2 となる列は，φ で途中で y 座標が負になり y₆ = 0 となる列に移る
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_forall, not_le] at hs ⊢
    have hit6 : ∃ k ≤ 6, ∑ j with j.val < k, (![0, 1, -1] : Fin 3 → ℤ) (s j) = -1 :=
      exists_eq_neg_one s (by rw [← htot, hs]; norm_num)
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hk, e⟩ := (hhit s le_rfl).2 hit6
      refine ⟨k, mem_Icc.2 ⟨?_, hk⟩, by rw [e]; norm_num⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simp at e
      · exact hk'
    · rw [htot, hY s le_rfl, ite_eq_left hit6, ← htot, hs]
      norm_num

/-- (3) 別解（反射原理）：y₆ = 0 となる 141 通りの動き方から，途中で y 座標が負になる
90 通り（y₆ = -2 となる動き方と同じ数）を除いた 51 通りで，確率は 51/729 = 17/243。 -/
theorem part3 :
    prob 6 (fun ω ↦ (∀ k ∈ Icc (1 : ℕ) 5, 0 ≤ (pos ω k).2) ∧ (pos ω 6).2 = 0) = 17 / 243 := by
  have h := card_filter_add_card_filter_not
    (s := ({s : Fin 6 → Fin 3 | ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0} : Finset _))
    (fun s ↦ ∀ m ∈ Icc (1 : ℕ) 6, 0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i))
  rw [filter_filter, filter_filter, card_sum_eq_zero] at h
  have e₁ : #{s : Fin 6 → Fin 3 | ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0 ∧
      ∀ m ∈ Icc (1 : ℕ) 6, 0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)} =
      #{s : Fin 6 → Fin 3 | (∀ m ∈ Icc (1 : ℕ) 6,
        0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
          ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0} :=
    congrArg card (filter_congr fun _ _ ↦ and_comm)
  have e₂ : #{s : Fin 6 → Fin 3 | ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0 ∧
      ¬∀ m ∈ Icc (1 : ℕ) 6, 0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)} = 90 := by
    rw [← card_sum_eq_neg_two, ← card_reflect]
    exact congrArg card (filter_congr fun _ _ ↦ and_comm)
  rw [e₁, e₂] at h
  rw [prob_eq _ (fun s ↦ (∀ m ∈ Icc (1 : ℕ) 6,
    0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
      ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0) part3_iff,
    show #{s : Fin 6 → Fin 3 | (∀ m ∈ Icc (1 : ℕ) 6,
      0 ≤ ∑ i with i.val < m, (![0, 1, -1] : Fin 3 → ℤ) (s i)) ∧
        ∑ i, (![0, 1, -1] : Fin 3 → ℤ) (s i) = 0} = 51 by omega]
  norm_num

end Alt.Reflection

end NyushiMath.Chiba.Y2025.General.Problem05
