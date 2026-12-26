module

public import Mathlib
import NyushiMath.Lib.Combinatorics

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
  rw [NyushiMath.card_filter_snoc, Fintype.sum_bool]
  simp only [card_filter, Fin.snoc_last, Y_snoc]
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
  rw [NyushiMath.card_filter_snoc, Fintype.sum_bool, NyushiMath.card_filter_snoc,
    NyushiMath.card_filter_snoc]
  simp only [Fintype.sum_bool, Y_snoc_false_snoc, odd_Y_snoc_true_snoc_iff]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n + 1) → Bool)))
    fun s ↦ Odd (Y (Fin.snoc (Fin.snoc s true : Fin (n + 2) → Bool) false : Fin (n + 3) → Bool))
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  linarith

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

namespace Alt.EvenFlips

/-- 隣り合う2項の積の和を，偶数番目の項でまとめる：x₁x₂ + x₂x₃ + … + x_{n-1}x_n の各項は，偶数番目の
x_k をちょうど1つ含む（n が偶数のときは x_n x_{n+1} を補っておく）。 -/
theorem sum_mul_eq_sum_even (x : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 2 n, x (k - 1) * x k + (if Even n then x n * x (n + 1) else 0) =
      ∑ k ∈ Icc 1 n with Even k, x k * (x (k - 1) + x (k + 1)) := by
  rw [sum_filter]
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ← ih, Nat.add_sub_cancel]
    by_cases h : Even n
    · simp [h, Nat.even_add_one]
    · simp only [h, Nat.even_add_one, not_false_eq_true, ite_true, ite_false]
      ring

/-- Y_n = Σ_{k 偶数} X_k (X_{k-1} + X_{k+1})（k = n のときは X_{n+1} = 0 とみる）。 -/
theorem Y_eq {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Bool) :
    Y s = ∑ k ∈ Icc 1 n with Even k, X s k * (X s (k - 1) + X s (k + 1)) := by
  have h : X s (n + 1) = 0 := dite_eq_right (by omega)
  rw [← sum_mul_eq_sum_even _ hn, h]
  simp [Y]

/-- X_{k-1} + X_{k+1} が奇数となる偶数 k（1 ≤ k ≤ n）の集合。 -/
def oddSums {n : ℕ} (s : Fin n → Bool) : Set ℕ :=
  {k | k ∈ Icc 1 n ∧ Even k ∧ Odd (X s (k - 1) + X s (k + 1))}

/-- j 回目の結果だけを反転した出方。 -/
def flip {n : ℕ} (s : Fin n → Bool) (j : ℕ) : Fin n → Bool :=
  fun i ↦ s i ^^ decide (i.val + 1 = j)

/-- 同じ回を2度反転するともとに戻る。 -/
theorem flip_flip {n : ℕ} (s : Fin n → Bool) (j : ℕ) : flip (flip s j) j = s := by
  funext i
  simp [flip]

/-- j 回目を反転しても，ほかの回の X_k は変わらない。 -/
theorem X_flip_of_ne {n : ℕ} (s : Fin n → Bool) {j k : ℕ} (h : k ≠ j) :
    X (flip s j) k = X s k := by
  unfold X
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · have : ¬(k - 1 + 1 = j) := by omega
    rw [dite_eq_left hk, dite_eq_left hk]
    simp only [flip, this, decide_false, Bool.xor_false]
  · simp [hk]

/-- j 回目を反転すると，X_j の 0，1 が入れ替わる。 -/
theorem odd_X_flip {n : ℕ} (s : Fin n → Bool) {j : ℕ} (hj : j ∈ Icc 1 n) :
    Odd (X (flip s j) j) ↔ ¬Odd (X s j) := by
  rw [mem_Icc] at hj
  have : j - 1 + 1 = j := by omega
  unfold X
  rw [dite_eq_left hj, dite_eq_left hj]
  simp only [flip, this, decide_true, Bool.xor_true]
  cases s ⟨j - 1, by omega⟩ <;> simp

/-- 偶数回目を反転しても奇数回目の結果は変わらないので，X_{k-1} + X_{k+1} が奇数となる偶数 k の
集合も変わらない。 -/
theorem oddSums_flip {n : ℕ} (s : Fin n → Bool) {j : ℕ} (hj : Even j) :
    oddSums (flip s j) = oddSums s := by
  ext k
  simp only [oddSums, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hk he
  rw [mem_Icc] at hk
  rw [X_flip_of_ne s (by grind : k - 1 ≠ j), X_flip_of_ne s (by grind : k + 1 ≠ j)]

/-- X_{j-1} + X_{j+1} が奇数となる偶数 j について，j 回目だけを反転すると Y_n の偶奇が
入れ替わる。 -/
theorem odd_Y_flip {n : ℕ} (hn : 1 ≤ n) (s : Fin n → Bool) {j : ℕ} (hj : j ∈ oddSums s) :
    Odd (Y (flip s j)) ↔ ¬Odd (Y s) := by
  obtain ⟨hj1, hje, hjo⟩ := hj
  have hmem : j ∈ (Icc 1 n).filter Even := mem_filter.2 ⟨hj1, hje⟩
  have hj1' := mem_Icc.1 hj1
  -- 偶数回目どうしは別々の項に入るので，ほかの項は変わらない。
  have hrest : ∑ k ∈ ((Icc 1 n).filter Even).erase j,
        X (flip s j) k * (X (flip s j) (k - 1) + X (flip s j) (k + 1)) =
      ∑ k ∈ ((Icc 1 n).filter Even).erase j, X s k * (X s (k - 1) + X s (k + 1)) := by
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [mem_erase, mem_filter, mem_Icc] at hk
    rw [X_flip_of_ne s hk.1, X_flip_of_ne s (by grind : k - 1 ≠ j),
      X_flip_of_ne s (by grind : k + 1 ≠ j)]
  rw [Y_eq hn, Y_eq hn, ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem, hrest,
    X_flip_of_ne s (by omega : j - 1 ≠ j), X_flip_of_ne s (by omega : j + 1 ≠ j)]
  simp only [Nat.odd_add', Nat.odd_mul, odd_X_flip s hj1, hjo, and_true, ← Nat.not_odd_iff_even]
  tauto

/-- X_{k-1} + X_{k+1} が奇数となる偶数 k がなければ，Y_n は偶数。 -/
theorem not_odd_Y {n : ℕ} (hn : 1 ≤ n) {s : Fin n → Bool} (h : oddSums s = ∅) : ¬Odd (Y s) := by
  rw [Nat.not_odd_iff_even, Y_eq hn]
  refine even_sum _ fun k hk ↦ ?_
  obtain ⟨hk1, hke⟩ := mem_filter.1 hk
  refine Even.mul_left (Nat.not_odd_iff_even.1 fun ho ↦ ?_) _
  exact Set.eq_empty_iff_forall_notMem.1 h k ⟨hk1, hke, ho⟩

open scoped Classical in
/-- X_{k-1} + X_{k+1} が奇数となる最小の偶数 k について k 回目だけを反転すると，Y_n が奇数の出方と，
そのような k があって Y_n が偶数の出方が1対1に対応する。 -/
theorem card_odd_eq {n : ℕ} (hn : 1 ≤ n) :
    #{s : Fin n → Bool | Odd (Y s)} =
      #{s : Fin n → Bool | (oddSums s).Nonempty ∧ ¬Odd (Y s)} := by
  -- 反転で集合 `oddSums s` は変わらないので，最小の k も変わらない。
  have hinv : ∀ s : Fin n → Bool, (oddSums s).Nonempty →
      oddSums (flip s (sInf (oddSums s))) = oddSums s :=
    fun s hs ↦ oddSums_flip s (Nat.sInf_mem hs).2.1
  have hne : ∀ s : Fin n → Bool, Odd (Y s) → (oddSums s).Nonempty :=
    fun s hs ↦ Set.ne_empty_iff_nonempty.1 fun h ↦ not_odd_Y hn h hs
  refine card_nbij' (fun s ↦ flip s (sInf (oddSums s))) (fun s ↦ flip s (sInf (oddSums s)))
    ?_ ?_ ?_ ?_ <;> intro s hs <;> simp only [coe_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hs ⊢
  · have h := hne s hs
    exact ⟨(hinv s h).symm ▸ h, fun h' ↦ (odd_Y_flip hn s (Nat.sInf_mem h)).1 h' hs⟩
  · exact (odd_Y_flip hn s (Nat.sInf_mem hs.1)).2 hs.2
  · rw [hinv s (hne s hs), flip_flip]
  · rw [hinv s hs.1, flip_flip]

/-- X_{k-1} + X_{k+1} が奇数となる偶数 k がない ⇔ 奇数回目の結果 X₁，X₃，X₅，… がすべて等しい
（n が偶数のときは X_{n+1} = 0 まで含めて）。 -/
theorem oddSums_eq_empty_iff {n : ℕ} (s : Fin n → Bool) :
    oddSums s = ∅ ↔ ∀ j ≤ n / 2, X s (2 * j + 1) = X s 1 := by
  have hX : ∀ k, X s k ≤ 1 := fun k ↦ by
    unfold X
    split_ifs <;> omega
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have h1 := h (2 * j + 2)
      simp only [oddSums, Set.mem_ofPred_eq, mem_Icc, not_and, Nat.not_odd_iff_even] at h1
      have h2 := h1 (by omega) ⟨j + 1, by ring⟩
      rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega, ih (by omega)] at h2
      have h3 := hX 1
      have h4 := hX (2 * j + 2 + 1)
      rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring]
      obtain ⟨c, hc⟩ := h2
      omega
  · rintro h k ⟨hk, ⟨j, rfl⟩, ho⟩
    rw [mem_Icc] at hk
    have h1 := h (j - 1) (by omega)
    have h2 := h j (by omega)
    rw [show 2 * (j - 1) + 1 = j + j - 1 by omega] at h1
    rw [show 2 * j + 1 = j + j + 1 by omega] at h2
    rw [h1, h2] at ho
    exact Nat.not_odd_iff_even.2 ⟨_, rfl⟩ ho

/-- X_{i+1} は，i + 1 回目が表なら 1，裏なら 0。 -/
theorem X_succ {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    X s (i.val + 1) = if s i then 1 else 0 := by
  unfold X
  rw [dite_eq_left ⟨by omega, by omega⟩]
  rfl

/-- 奇数回目がすべて同じ結果 b である出方は，偶数回目（⌊n/2⌋ 回）が自由なので 2^⌊n/2⌋ 通り。 -/
theorem card_const (n : ℕ) (b : Bool) :
    #{s : Fin n → Bool | ∀ i : Fin n, Even i.val → s i = b} = 2 ^ (n / 2) := by
  have h : ({s : Fin n → Bool | ∀ i : Fin n, Even i.val → s i = b} : Finset _) =
      Fintype.piFinset fun i ↦ if Even i.val then {b} else univ := by
    ext s
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i ↦ ?_
    split_ifs with hi <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  have h' : ∀ i : Fin n, #(if Even i.val then {b} else univ : Finset Bool) =
      if Even i.val then 1 else 2 := fun i ↦ by split_ifs <;> simp
  simp only [h']
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ if Even i then 1 else 2) n]
  clear h h'
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    split_ifs with hn
    · rw [mul_one, show (n + 1) / 2 = n / 2 by grind]
    · rw [← pow_succ, show (n + 1) / 2 = n / 2 + 1 by grind]

open scoped Classical in
/-- X_{k-1} + X_{k+1} が奇数となる偶数 k がない出方は 2^⌊(n+1)/2⌋ 通り：n = 2m なら
X₁ = X₃ = … = X_{2m-1} = 0 の 2^m 通り，n = 2m + 1 なら X₁ = X₃ = … = X_{2m+1} の 2 · 2^m 通り。 -/
theorem card_oddSums_empty {n : ℕ} (hn : 1 ≤ n) :
    #{s : Fin n → Bool | oddSums s = ∅} = 2 ^ ((n + 1) / 2) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 1) / 2 = 2 * m / 2 by omega, ← card_const (2 * m) false]
    congr 1
    refine filter_congr fun s _ ↦ ?_
    rw [oddSums_eq_empty_iff]
    constructor
    · rintro h i ⟨j, hj⟩
      -- X_{i+1} = X₁ = X_{n+1} = 0。
      have h1 := h j (by omega)
      have h2 := h m (by omega)
      have h3 : X s (2 * m + 1) = 0 := dite_eq_right (by omega)
      rw [← h2, h3, show 2 * j + 1 = i.val + 1 by omega, X_succ] at h1
      simpa using h1
    · intro h
      have h0 : ∀ j ≤ m, X s (2 * j + 1) = 0 := fun j hj ↦ by
        rcases hj.lt_or_eq with hj | rfl
        · have := X_succ s ⟨2 * j, by omega⟩
          rwa [h ⟨2 * j, by omega⟩ (even_two_mul j)] at this
        · exact dite_eq_right (by omega)
      intro j hj
      rw [h0 j (by omega), ← h0 0 (by omega)]
  · have h : ({s : Fin (2 * m + 1) → Bool | oddSums s = ∅} : Finset _) =
        ({s : Fin (2 * m + 1) → Bool | ∀ i, Even i.val → s i = true} : Finset _) ∪
          ({s : Fin (2 * m + 1) → Bool | ∀ i, Even i.val → s i = false} : Finset _) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_union]
      rw [oddSums_eq_empty_iff]
      have h1 : X s 1 = if s 0 then 1 else 0 := X_succ s 0
      constructor
      · intro h
        have h2 : ∀ i : Fin (2 * m + 1), Even i.val → s i = s 0 := by
          rintro i ⟨j, hj⟩
          have h3 := h j (by omega)
          rw [show 2 * j + 1 = i.val + 1 by omega, X_succ, h1] at h3
          cases hi : s i <;> cases h0 : s 0 <;> simp_all
        cases h0 : s 0
        · exact Or.inr (h0 ▸ h2)
        · exact Or.inl (h0 ▸ h2)
      · intro h j hj
        have h3 : X s (2 * j + 1) = _ := X_succ s ⟨2 * j, by omega⟩
        rw [h3, h1]
        rcases h with h | h <;> rw [h ⟨2 * j, by omega⟩ (even_two_mul j), h 0 Even.zero]
    have hd : Disjoint
        ({s : Fin (2 * m + 1) → Bool | ∀ i, Even i.val → s i = true} : Finset _)
        ({s : Fin (2 * m + 1) → Bool | ∀ i, Even i.val → s i = false} : Finset _) := by
      refine disjoint_filter.2 fun s _ h h' ↦ ?_
      have := (h 0 Even.zero).symm.trans (h' 0 Even.zero)
      simp at this
    rw [h, card_union_of_disjoint hd, card_const, card_const,
      show (2 * m + 1 + 1) / 2 = (2 * m + 1) / 2 + 1 by omega, pow_succ]
    ring

/-- 2ⁿ 通りの出方のうち，Y_n が奇数の出方は (2ⁿ - 2^⌊(n+1)/2⌋)/2 通り。 -/
theorem two_mul_card_odd {n : ℕ} (hn : 1 ≤ n) :
    2 * #{s : Fin n → Bool | Odd (Y s)} + 2 ^ ((n + 1) / 2) = 2 ^ n := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
    fun s ↦ Odd (Y s)
  have h2 := card_filter_add_card_filter_not (s := ({s | ¬Odd (Y s)} : Finset (Fin n → Bool)))
    fun s ↦ oddSums s = ∅
  rw [filter_filter, filter_filter] at h2
  have h3 : #{s : Fin n → Bool | ¬Odd (Y s) ∧ oddSums s = ∅} = 2 ^ ((n + 1) / 2) := by
    rw [← card_oddSums_empty hn]
    congr 1
    exact filter_congr fun s _ ↦ ⟨And.right, fun h ↦ ⟨not_odd_Y hn h, h⟩⟩
  have h4 : #{s : Fin n → Bool | ¬Odd (Y s) ∧ ¬oddSums s = ∅} =
      #{s : Fin n → Bool | Odd (Y s)} := by
    rw [card_odd_eq hn]
    congr 1
    exact filter_congr fun s _ ↦ by rw [and_comm, ← Set.ne_empty_iff_nonempty]
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
  omega

/-- 別解（偶数回目の硬貨の反転）：Y_n が奇数である確率は p_n = 1/2 - 1/2^(⌊n/2⌋ + 1) である
（n が偶数なら 1/2 - 1/2^(n/2 + 1)，奇数なら 1/2 - 1/2^((n + 1)/2)）。 -/
theorem main (n : ℕ) (hn : 2 ≤ n) : p n = 1 / 2 - 1 / 2 ^ (n / 2 + 1) := by
  have h : (2 * #{s : Fin n → Bool | Odd (Y s)} + 2 ^ ((n + 1) / 2) : ℚ) = 2 ^ n := by
    exact_mod_cast two_mul_card_odd (by omega : 1 ≤ n)
  have hpow : (2 : ℚ) ^ n = 2 ^ ((n + 1) / 2) * 2 ^ (n / 2) := by
    rw [← pow_add]
    congr 1
    omega
  unfold p
  rw [show (#{s : Fin n → Bool | Odd (Y s)} : ℚ) = (2 ^ n - 2 ^ ((n + 1) / 2)) / 2 by linarith,
    hpow, pow_succ]
  field_simp

end Alt.EvenFlips

end NyushiMath.Kyoto.Y2025.Science.Problem06
