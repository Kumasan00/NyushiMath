module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem06/README.md)

硬貨を n 回投げた結果を `s : Fin n → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem06

open Finset

/-- k 回目（1 ≤ k ≤ n）に表が出たら 1，裏が出たら 0 とする X_k。範囲外の k では 0 とするが，
Y_n では k - 1 は 1, …, n - 1，k は 2, …, n を動くので使われない。 -/
def X {n : ℕ} (s : Fin n → Bool) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ n then (if s ⟨k - 1, by omega⟩ then 1 else 0) else 0

/-- Y_n = Σ_{k=2}^{n} X_{k-1} X_k。 -/
def Y {n : ℕ} (s : Fin n → Bool) : ℕ := ∑ k ∈ Icc 2 n, X s (k - 1) * X s k

/-- Y_n が奇数である確率 p_n：2ⁿ 通りの硬貨の出方のうち Y_n が奇数となるものの割合。 -/
def p (n : ℕ) : ℚ := ((univ.filter fun s : Fin n → Bool ↦ Odd (Y s)).card : ℚ) / 2 ^ n

/-- n + 1 回投げたとき，Y_{n+1} の偶奇が `o`（奇数なら `true`）で，最後の n + 1 回目の結果が
`t` である出方の数。`o, t` が `(true, false), (false, false), (true, true), (false, true)` のとき，
2^(n+1) で割ったものが模範解答の a_{n+1}, b_{n+1}, c_{n+1}, d_{n+1} にあたる。 -/
def cnt (n : ℕ) (o t : Bool) : ℕ :=
  #{s : Fin (n + 1) → Bool | decide (Odd (Y s)) = o ∧ s (Fin.last n) = t}

/-- 最後に1回付け加えても，k ≤ n + 1 回目の X_k は変わらない。 -/
theorem X_snoc {n : ℕ} (s : Fin (n + 1) → Bool) (b : Bool) {k : ℕ} (hk : k ≤ n + 1) :
    X (Fin.snoc s b : Fin (n + 2) → Bool) k = X s k := by
  unfold X
  by_cases h : 1 ≤ k
  · rw [dite_eq_left ⟨h, by omega⟩, dite_eq_left ⟨h, hk⟩]
    have : (⟨k - 1, by omega⟩ : Fin (n + 2)) = Fin.castSucc ⟨k - 1, by omega⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Y_{n+2} = Y_{n+1} + X_{n+1} X_{n+2}：n + 2 回目の結果 b を付け加えると，n + 1 回目と
n + 2 回目がともに表のときだけ Y は 1 増える。 -/
theorem Y_snoc {n : ℕ} (s : Fin (n + 1) → Bool) (b : Bool) :
    Y (Fin.snoc s b : Fin (n + 2) → Bool) = Y s + if s (Fin.last n) && b then 1 else 0 := by
  unfold Y
  rw [sum_Icc_succ_top (by omega)]
  congr 1
  · refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    rw [X_snoc s b (by omega), X_snoc s b (by omega)]
  · rw [show n + 1 + 1 - 1 = n + 1 by omega, X_snoc s b le_rfl]
    unfold X
    rw [dite_eq_left ⟨by omega, le_rfl⟩, dite_eq_left ⟨by omega, le_rfl⟩]
    have h₁ : (⟨n + 1 + 1 - 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    have h₂ : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [h₁, h₂, Fin.snoc_last]
    cases s (Fin.last n) <;> cases b <;> rfl

/-- 状態遷移：直前が裏なら Y の偶奇は変わらず，直前が表なら今回表のときだけ偶奇が入れ替わる。
すなわち a_{n+1} = (a_n + c_n)/2，b_{n+1} = (b_n + d_n)/2，c_{n+1} = (a_n + d_n)/2，
d_{n+1} = (b_n + c_n)/2 を，出方の数で表したもの。 -/
theorem cnt_succ (n : ℕ) (o t : Bool) :
    cnt (n + 1) o t = cnt n o false + cnt n (o ^^ t) true := by
  unfold cnt
  simp only [card_filter]
  rw [← (Fin.snocEquiv fun _ : Fin (n + 2) ↦ Bool).sum_comp (fun s ↦
      if decide (Odd (Y s)) = o ∧ s (Fin.last (n + 1)) = t then 1 else 0),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, Y_snoc]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  cases s (Fin.last n) <;> cases t <;> cases o <;> by_cases hY : Odd (Y s) <;>
    simp [hY, Nat.odd_add_one]

/-- 4つの場合を合わせると全体の 2^(n+1) 通り（a_n + b_n + c_n + d_n = 1）。 -/
theorem cnt_total (n : ℕ) :
    cnt n true false + cnt n true true + cnt n false false + cnt n false true = 2 ^ (n + 1) := by
  unfold cnt
  simp only [card_filter, ← sum_add_distrib]
  rw [← show ∑ _s : Fin (n + 1) → Bool, 1 = 2 ^ (n + 1) by simp]
  refine sum_congr rfl fun s _ ↦ ?_
  cases s (Fin.last n) <;> by_cases hY : Odd (Y s) <;> simp [hY]

/-- Y_{n+1} が奇数となる出方は，最後が裏のものと表のものの和（p_n = a_n + c_n）。 -/
theorem card_odd (n : ℕ) :
    #{s : Fin (n + 1) → Bool | Odd (Y s)} = cnt n true false + cnt n true true := by
  unfold cnt
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  cases s (Fin.last n) <;> by_cases hY : Odd (Y s) <;> simp [hY]

/-- 遷移を2回たどると，（奇数の数）−（偶数の数）は2倍になる
（(a_{n+2} + c_{n+2}) - (b_{n+2} + d_{n+2}) = ((a_n + c_n) - (b_n + d_n))/2 を出方の数で表したもの）。 -/
theorem diff_add_two (n : ℕ) :
    ((cnt (n + 2) true false + cnt (n + 2) true true : ℤ) -
        (cnt (n + 2) false false + cnt (n + 2) false true)) =
      2 * ((cnt n true false + cnt n true true : ℤ) - (cnt n false false + cnt n false true)) := by
  simp only [cnt_succ, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
  push_cast
  ring

/-- 2回投げたとき：Y_2 が奇数となるのは表表の1通り（p_2 = 1/4）。 -/
theorem cnt_one : cnt 1 true false = 0 ∧ cnt 1 true true = 1 ∧ cnt 1 false false = 2 ∧
    cnt 1 false true = 1 := by
  decide

/-- 3回投げたとき：Y_3 が奇数となるのは表表裏，裏表表の2通り（p_3 = 1/4）。 -/
theorem cnt_two : cnt 2 true false = 1 ∧ cnt 2 true true = 1 ∧ cnt 2 false false = 3 ∧
    cnt 2 false true = 3 := by
  decide

/-- m + 2 回投げたとき，（奇数の数）−（偶数の数）= -2^⌊(m + 3)/2⌋。 -/
theorem diff_eq (m : ℕ) :
    ((cnt (m + 1) true false + cnt (m + 1) true true : ℤ) -
        (cnt (m + 1) false false + cnt (m + 1) false true)) = -2 ^ ((m + 3) / 2) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := cnt_one
    rw [h₁, h₂, h₃, h₄]
    norm_num
  | one =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := cnt_two
    rw [h₁, h₂, h₃, h₄]
    norm_num
  | more m ih _ =>
    rw [diff_add_two, ih, show (m + 2 + 3) / 2 = (m + 3) / 2 + 1 by omega, pow_succ]
    ring

/-- Y_n が奇数である確率は p_n = 1/2 - 1/2^(⌊n/2⌋ + 1) である（n が偶数なら 1/2 - 1/2^(n/2 + 1)，
奇数なら 1/2 - 1/2^((n + 1)/2)）。 -/
theorem main (n : ℕ) (hn : 2 ≤ n) : p n = 1 / 2 - 1 / 2 ^ (n / 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hk : m + 2 = (m + 3) / 2 + (m + 2) / 2 := by omega
  have ht : ((cnt (m + 1) true false + cnt (m + 1) true true + cnt (m + 1) false false +
      cnt (m + 1) false true : ℕ) : ℚ) = 2 ^ ((m + 3) / 2) * 2 ^ ((m + 2) / 2) := by
    rw [cnt_total, ← pow_add, ← hk]
    norm_num
  have hd : ((cnt (m + 1) true false + cnt (m + 1) true true : ℚ) -
      (cnt (m + 1) false false + cnt (m + 1) false true)) = -2 ^ ((m + 3) / 2) := by
    exact_mod_cast diff_eq m
  push_cast at ht
  have hO : (cnt (m + 1) true false + cnt (m + 1) true true : ℚ) =
      2 ^ ((m + 3) / 2) * (2 ^ ((m + 2) / 2) - 1) / 2 := by
    linear_combination (ht + hd) / 2
  unfold p
  rw [card_odd (m + 1)]
  push_cast
  rw [hO, show (2 : ℚ) ^ (m + 2) = 2 ^ ((m + 3) / 2) * 2 ^ ((m + 2) / 2) by
    rw [← pow_add, ← hk], pow_succ]
  field_simp

namespace Alt.LastFlip

/-- n + 2 回目が裏（X_{n+2} = 0）なら，末尾の2項 X_{n+1} X_{n+2}，X_{n+2} X_{n+3} はともに消え，
Y_{n+3} = Y_{n+1} となる。 -/
theorem Y_snoc_false_snoc {n : ℕ} (s : Fin (n + 1) → Bool) (b : Bool) :
    Y (Fin.snoc (Fin.snoc s false : Fin (n + 2) → Bool) b : Fin (n + 3) → Bool) = Y s := by
  rw [Y_snoc (Fin.snoc s false) b, Y_snoc s false, Fin.snoc_last]
  simp

/-- n + 2 回目が表（X_{n+2} = 1）なら，最後の n + 3 回目だけを反転すると Y_{n+3} の偶奇が
入れ替わる。 -/
theorem odd_Y_snoc_true_snoc_iff {n : ℕ} (s : Fin (n + 1) → Bool) :
    Odd (Y (Fin.snoc (Fin.snoc s true : Fin (n + 2) → Bool) true : Fin (n + 3) → Bool)) ↔
      ¬Odd (Y (Fin.snoc (Fin.snoc s true : Fin (n + 2) → Bool) false : Fin (n + 3) → Bool)) := by
  rw [Y_snoc (Fin.snoc s true) true, Y_snoc (Fin.snoc s true) false, Fin.snoc_last]
  simp [Nat.odd_add_one]

/-- 最後の2回で場合を分けて数える：n + 2 回目が表の出方では最後の1投を反転した対の一方だけが
奇数なので 2^(n+1) 通り，裏の出方では Y_{n+3} = Y_{n+1} なので Y_{n+1} が奇数の出方の2倍。 -/
theorem card_odd_add_two (n : ℕ) :
    #{s : Fin (n + 3) → Bool | Odd (Y s)} =
      2 ^ (n + 1) + 2 * #{s : Fin (n + 1) → Bool | Odd (Y s)} := by
  have split (k : ℕ) (f : (Fin (k + 1) → Bool) → ℕ) :
      ∑ s, f s = ∑ s : Fin k → Bool, (f (Fin.snoc s true) + f (Fin.snoc s false)) := by
    rw [← (Fin.snocEquiv fun _ : Fin (k + 1) ↦ Bool).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, ← sum_add_distrib]
    rfl
  simp only [card_filter]
  rw [split, ← show ∑ _s : Fin (n + 1) → Bool, 1 = 2 ^ (n + 1) by simp, mul_sum,
    ← sum_add_distrib, split]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [Y_snoc_false_snoc, odd_Y_snoc_true_snoc_iff]
  by_cases h : Odd (Y (Fin.snoc (Fin.snoc s true : Fin (n + 2) → Bool) false : Fin (n + 3) → Bool))
    <;> by_cases hY : Odd (Y s) <;> simp [h, hY]

/-- 漸化式 p_{n+3} = 1/4 + p_{n+1}/2，すなわち p_{n+3} - 1/2 = (p_{n+1} - 1/2)/2。 -/
theorem p_add_two (n : ℕ) : p (n + 3) = 1 / 4 + p (n + 1) / 2 := by
  unfold p
  rw [card_odd_add_two]
  push_cast
  field_simp
  ring

/-- 2回投げたとき：Y_2 が奇数となるのは表表の1通りなので p_2 = 1/4。 -/
theorem p_two : p 2 = 1 / 4 := by
  unfold p
  rw [show #{s : Fin 2 → Bool | Odd (Y s)} = 1 by decide]
  norm_num

/-- 3回投げたとき：Y_3 が奇数となるのは表表裏，裏表表の2通りなので p_3 = 1/4。 -/
theorem p_three : p 3 = 1 / 4 := by
  unfold p
  rw [show #{s : Fin 3 → Bool | Odd (Y s)} = 2 by decide]
  norm_num

/-- 別解（最後の硬貨の反転）：Y_n が奇数である確率は p_n = 1/2 - 1/2^(⌊n/2⌋ + 1) である
（n が偶数なら 1/2 - 1/2^(n/2 + 1)，奇数なら 1/2 - 1/2^((n + 1)/2)）。 -/
theorem main (n : ℕ) (hn : 2 ≤ n) : p n = 1 / 2 - 1 / 2 ^ (n / 2 + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [p_two]
    norm_num
  | one =>
    rw [p_three]
    norm_num
  | more m ih _ =>
    rw [show m + 2 + 2 = m + 1 + 3 by omega, p_add_two, show m + 1 + 1 = m + 2 by omega, ih,
      show (m + 1 + 3) / 2 + 1 = (m + 2) / 2 + 1 + 1 by omega, pow_succ]
    ring

end Alt.LastFlip

end NyushiMath.Kyoto.Y2025.Science.Problem06
