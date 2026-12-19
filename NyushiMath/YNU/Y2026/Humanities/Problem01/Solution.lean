module

public import Mathlib
import NyushiMath.Lib.Combinatorics

/-!
# 横浜国立大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Humanities.Problem01

open Finset

/-- コインを 1 回投げた結果：表（`heads`）または裏（`tails`）。 -/
inductive Coin
  | heads
  | tails
  deriving DecidableEq, Fintype

/-- 図の ● 印で表された格子点：y = 0 と y = 1 では x = 0, 1, 2, 3，y = 2 では x = 1, 2, 3，
y = 3 では x = 2, 3。 -/
def dots : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (3, 1), (1, 2), (2, 2), (3, 2),
    (2, 3), (3, 3)}

/-- 原点 O。 -/
def O : ℤ × ℤ := (0, 0)

/-- 点 A(3, 3)。 -/
def A : ℤ × ℤ := (3, 3)

/-- 操作 (*)：点 (x, y) に止まっている点 Q を，表が出たら x ≤ 1 のとき (x + 2, y)，x = 2 のとき
(x + 1, y)，x = 3 のとき (x, y + 1) に，裏が出たら (x, y) が (0, 1)，(1, 2)，(2, 3) のとき
(x + 1, y)，(0, 0)，(1, 1)，(2, 2)，(3, 2) のとき (x, y + 1)，上記以外のとき (x, y + 2) に動かす。
表で x ≥ 4 の場合は ● 印の格子点では起こらないので，値は使わない（`move_mem_dots`）。 -/
def move : ℤ × ℤ → Coin → ℤ × ℤ
  | (x, y), .heads =>
    if x ≤ 1 then (x + 2, y) else if x = 2 then (x + 1, y) else if x = 3 then (x, y + 1)
    else (x, y)
  | (x, y), .tails =>
    if (x, y) ∈ ({(0, 1), (1, 2), (2, 3)} : Finset (ℤ × ℤ)) then (x + 1, y)
    else if (x, y) ∈ ({(0, 0), (1, 1), (2, 2), (3, 2)} : Finset (ℤ × ℤ)) then (x, y + 1)
    else (x, y + 2)

/-- 点 Q が A 以外の ● 印の格子点に止まっているとき，操作 (*) で動かした先も ● 印の格子点。 -/
theorem move_mem_dots {p : ℤ × ℤ} (hp : p ∈ dots) (hA : p ≠ A) (c : Coin) : move p c ∈ dots := by
  -- ● 印の 13 点と表・裏の 26 通りを調べる
  simp only [dots, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases c <;> first | exact absurd rfl hA | decide

/-- 原点 O から，コインの結果の列 l（先頭が 1 回目）のとおりに操作 (*) を行ったあとの点 Q の
位置。 -/
def pos (l : List Coin) : ℤ × ℤ := l.foldl move O

/-- 問題文の例：1 回目に裏，2 回目に表が出ると，点 Q は (0, 0) から (0, 1)，(2, 1) と動く。 -/
theorem pos_example : pos [.tails] = (0, 1) ∧ pos [.tails, .heads] = (2, 1) := by
  decide

/-- 結果の列 l の最後の回で点 Q が A に到達する：l のとおりに操作したあとの位置が A で，それより
前の各時点（最初の j 回（j < l の長さ）のあと）の位置は A でない。A に止まったらこれ以上操作を
行わないので，操作の列はちょうどこの l である。 -/
def ReachesAtLast (l : List Coin) : Prop :=
  pos l = A ∧ ∀ j < l.length, pos (l.take j) ≠ A

/-- 結果の列 l のとおりに操作する間に，点 Q が点 p に止まる：最初の j 回（j ≤ l の長さ。j = 0 は
最初の位置 O）のあとの位置が p となる j がある。 -/
def StopsAt (p : ℤ × ℤ) (l : List Coin) : Prop :=
  ∃ j ≤ l.length, pos (l.take j) = p

open Classical in
/-- 操作 (*) をちょうど k 回行って点 Q が A に到達し，かつ，結果の列が事象 E を満たす確率：
k 回の結果の列 ω（どれも確率 (1/2)^k）のうち，k 回目に A に到達し E を満たすものの割合。 -/
noncomputable def probEnd (E : List Coin → Prop) (k : ℕ) : ℝ :=
  #{ω : Fin k → Coin | ReachesAtLast (List.ofFn ω) ∧ E (List.ofFn ω)} / 2 ^ k

/-- l のあとにもう 1 回操作したときの位置：pos (l ++ [c]) = move (pos l) c。 -/
theorem pos_append_singleton (l : List Coin) (c : Coin) : pos (l ++ [c]) = move (pos l) c := by
  simp [pos]

/-- 操作 (*) 1 回で，x 方向・y 方向の移動はそれぞれ 2 以下なので，⌈x/2⌉ + ⌈y/2⌉ は 1 以下しか
増えない。 -/
theorem half_move_le (p : ℤ × ℤ) (c : Coin) :
    ((move p c).1 + 1) / 2 + ((move p c).2 + 1) / 2 ≤ (p.1 + 1) / 2 + (p.2 + 1) / 2 + 1 := by
  obtain ⟨x, y⟩ := p
  cases c <;> simp only [move] <;> split_ifs <;> dsimp only <;> omega

/-- l のとおりに操作したあとの位置 (x, y) について，⌈x/2⌉ + ⌈y/2⌉ は操作の回数以下。 -/
theorem half_pos_le (l : List Coin) :
    ((pos l).1 + 1) / 2 + ((pos l).2 + 1) / 2 ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l c ih =>
    rw [pos_append_singleton, List.length_append, List.length_singleton]
    have := half_move_le (pos l) c
    push_cast
    omega

/-- A(3, 3) に止まるには，x 方向・y 方向にそれぞれ 2 回以上の移動が要るので，操作は 4 回以上
要る。 -/
theorem four_le_length_of_pos_eq {l : List Coin} (h : pos l = A) : 4 ≤ l.length := by
  have := half_pos_le l
  rw [h] at this
  simp only [A] at this
  omega

/-- ● 印の格子点の x 座標は 3 以下。 -/
theorem fst_le_of_mem_dots {p : ℤ × ℤ} (hp : p ∈ dots) : p.1 ≤ 3 := by
  simp only [dots, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- x ≤ 3 の点からの操作 (*) で，x 座標か y 座標が 1 以上増えるので，x + y は 1 以上増える。 -/
theorem add_lt_move {p : ℤ × ℤ} (hp : p.1 ≤ 3) (c : Coin) :
    p.1 + p.2 < (move p c).1 + (move p c).2 := by
  obtain ⟨x, y⟩ := p
  dsimp only at hp
  cases c <;> simp only [move] <;> split_ifs <;> dsimp only <;> omega

/-- 途中で A に止まらずに l のとおりに操作すると，点 Q は ● 印の格子点にあり，x + y は操作の
回数以上。 -/
theorem mem_dots_and_length_le {l : List Coin} (h : ∀ j < l.length, pos (l.take j) ≠ A) :
    pos l ∈ dots ∧ (l.length : ℤ) ≤ (pos l).1 + (pos l).2 := by
  induction l using List.reverseRecOn with
  | nil => decide
  | append_singleton l c ih =>
    have hl : ∀ j ≤ l.length, (l ++ [c]).take j = l.take j := fun j hj ↦
      List.take_append_of_le_length hj
    have hA : pos l ≠ A := by
      simpa [hl l.length le_rfl] using h l.length (by simp)
    obtain ⟨hd, hn⟩ := ih fun j hj ↦ by
      simpa [hl j hj.le] using h j (by simp; omega)
    rw [pos_append_singleton, List.length_append, List.length_singleton]
    have := add_lt_move (fst_le_of_mem_dots hd) c
    exact ⟨move_mem_dots hd hA c, by push_cast; omega⟩

/-- ● 印の格子点で x + y ≥ 6 となるのは A だけ。 -/
theorem eq_A_of_mem_dots {p : ℤ × ℤ} (hp : p ∈ dots) (h : 6 ≤ p.1 + p.2) : p = A := by
  simp only [dots, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp only at h; omega)

/-- A に到達するまでの操作の回数は 6 以下：6 回の操作で A に止まらなければ x + y ≥ 6 の ● 印の
格子点にあるが，それは A だけ。 -/
theorem length_le_six {l : List Coin} (h : ReachesAtLast l) : l.length ≤ 6 := by
  by_contra! hl
  have hal : ∀ j < (l.take 6).length, pos ((l.take 6).take j) ≠ A := by
    intro j hj
    rw [List.take_take, min_eq_left (by simp at hj; omega)]
    exact h.2 j (by simp at hj; omega)
  obtain ⟨hd, hs⟩ := mem_dots_and_length_le hal
  have h6 : (l.take 6).length = 6 := by simp; omega
  exact h.2 6 hl (eq_A_of_mem_dots hd (by rw [h6] at hs; exact_mod_cast hs))

/-- A に到達するまでの操作の回数は 4，5，6 のいずれか。 -/
theorem length_mem_of_reachesAtLast {l : List Coin} (h : ReachesAtLast l) :
    l.length ∈ ({4, 5, 6} : Finset ℕ) := by
  have := four_le_length_of_pos_eq h.1
  have := length_le_six h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- 4，5，6 回目以外に A に到達する確率は 0。 -/
theorem probEnd_eq_zero (E : List Coin → Prop) {k : ℕ} (hk : k ∉ ({4, 5, 6} : Finset ℕ)) :
    probEnd E k = 0 := by
  classical
  rw [probEnd, div_eq_zero_iff]
  left
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ω _ h
  exact hk (by simpa using length_mem_of_reachesAtLast h.1)

/-- 到達する確率の和は，4，5，6 回目に到達する確率の和。 -/
theorem hasSum_probEnd (E : List Coin → Prop) :
    HasSum (probEnd E) (probEnd E 4 + probEnd E 5 + probEnd E 6) := by
  have h : HasSum (probEnd E) (∑ k ∈ {4, 5, 6}, probEnd E k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ probEnd_eq_zero E hk
  simpa [add_assoc] using h

/-- l ++ [c] の最後の回で A に到達するのは，l のとおりに操作する間（最初の位置と l のあとを含む）
に A に止まらず，最後の操作で A に動くとき。 -/
theorem reachesAtLast_append_singleton (l : List Coin) (c : Coin) :
    ReachesAtLast (l ++ [c]) ↔ (∀ j ≤ l.length, pos (l.take j) ≠ A) ∧ move (pos l) c = A := by
  rw [ReachesAtLast, pos_append_singleton, List.length_append, List.length_singleton, and_comm]
  refine and_congr_left' ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · simpa [List.take_append_of_le_length hj] using h j (by omega)
  · rw [List.take_append_of_le_length (by omega)]
    exact h j (by omega)

/-- 4 回未満の操作で A に止まることはない。 -/
theorem pos_take_ne_A (l : List Coin) {j : ℕ} (hj : j < 4) : pos (l.take j) ≠ A := fun h ↦ by
  have := four_le_length_of_pos_eq h
  simp only [List.length_take] at this
  omega

/-- 4 回の操作のあとの位置は A，(3, 2)，(2, 2) のいずれか（4 回の結果 16 通りを書き出す）。 -/
theorem pos_of_length_eq_four {l : List Coin} (hl : l.length = 4) :
    pos l = A ∨ pos l = (3, 2) ∨ pos l = (2, 2) := by
  match l, hl with
  | [a, b, c, d], _ => cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- 5 回目に A に到達するのは，4 回の操作のあとに (3, 2) にあるとき（そこからは表でも裏でも
A に動く）。 -/
theorem reachesAtLast_five {l : List Coin} (hl : l.length = 4) (c : Coin) :
    ReachesAtLast (l ++ [c]) ↔ pos l = (3, 2) := by
  rw [reachesAtLast_append_singleton, hl]
  constructor
  · rintro ⟨h, hc⟩
    have hA : pos l ≠ A := by simpa [← hl] using h 4 le_rfl
    rcases pos_of_length_eq_four hl with h' | h' | h'
    · exact absurd h' hA
    · exact h'
    · rw [h'] at hc
      exact absurd hc (by cases c <;> decide)
  · intro h
    refine ⟨fun j hj ↦ ?_, by rw [h]; cases c <;> decide⟩
    rcases hj.lt_or_eq with hj | rfl
    · exact pos_take_ne_A l hj
    · rw [← hl, List.take_length, h]
      decide

/-- 6 回目に A に到達するのは，4 回の操作のあとに (2, 2) にあるとき（そこから (3, 2) か (2, 3)
に動き，次に A に動く）。 -/
theorem reachesAtLast_six {l : List Coin} (hl : l.length = 4) (c d : Coin) :
    ReachesAtLast (l ++ [c] ++ [d]) ↔ pos l = (2, 2) := by
  rw [reachesAtLast_append_singleton, List.length_append, List.length_singleton, hl,
    pos_append_singleton]
  have h4 : (l ++ [c]).take 4 = l := by
    rw [List.take_append_of_le_length hl.ge, ← hl, List.take_length]
  have h5 : (l ++ [c]).take 5 = l ++ [c] := List.take_of_length_le (by simp [hl])
  constructor
  · rintro ⟨h, -⟩
    have hA4 : pos l ≠ A := by simpa [h4] using h 4 (by omega)
    have hA5 : move (pos l) c ≠ A := by simpa [h5, pos_append_singleton] using h 5 le_rfl
    rcases pos_of_length_eq_four hl with h' | h' | h'
    · exact absurd h' hA4
    · rw [h'] at hA5
      exact absurd (by cases c <;> decide) hA5
    · exact h'
  · intro h
    refine ⟨fun j hj ↦ ?_, by rw [h]; cases c <;> cases d <;> decide⟩
    rcases (show j < 4 ∨ j = 4 ∨ j = 5 by omega) with hj | rfl | rfl
    · rw [List.take_append_of_le_length (by omega)]
      exact pos_take_ne_A l hj
    · rw [h4, h]
      decide
    · rw [h5, pos_append_singleton, h]
      cases c <;> decide

/-- 最初の n 回の列 ω と最後の 1 回 c をつないだ結果の列。 -/
theorem ofFn_snoc {n : ℕ} (ω : Fin n → Coin) (c : Coin) :
    List.ofFn (Fin.snoc ω c : Fin (n + 1) → Coin) = List.ofFn ω ++ [c] := by
  simp only [List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

/-- 4 回の操作のあと (3, 2) にある結果の列は 4 通り（4 回の結果 16 通りを書き出す）。 -/
theorem card_pos_eq_three_two : #{ω : Fin 4 → Coin | pos (List.ofFn ω) = (3, 2)} = 4 := by
  decide

/-- 4 回の操作のあと (2, 2) にある結果の列は 1 通り（4 回の結果 16 通りを書き出す）。 -/
theorem card_pos_eq_two_two : #{ω : Fin 4 → Coin | pos (List.ofFn ω) = (2, 2)} = 1 := by
  decide

/-- 操作を 4 回行って A に到達する確率は 11/16（4 回の結果 16 通りを書き出す）。 -/
theorem probEnd_true_four : probEnd (fun _ ↦ True) 4 = 11 / 16 := by
  have h : #{ω : Fin 4 → Coin | pos (List.ofFn ω) = A ∧
      ∀ j : ℕ, j < 4 → pos ((List.ofFn ω).take j) ≠ A} = 11 := by
    decide
  rw [probEnd]
  convert congrArg (fun n : ℕ ↦ (n : ℝ) / 2 ^ 4) h using 4
  · ext ω
    simp [ReachesAtLast]
  · norm_num

/-- コインの出方は表・裏の 2 通り。 -/
theorem card_coin : Fintype.card Coin = 2 := rfl

open Classical in
/-- n + 1 回目に A に到達する確率を，最初の n 回の列と最後の 1 回に分けて数える。 -/
theorem probEnd_succ (E : List Coin → Prop) (n : ℕ) :
    probEnd E (n + 1) = ((∑ c : Coin, #{ω : Fin n → Coin |
      ReachesAtLast (List.ofFn ω ++ [c]) ∧ E (List.ofFn ω ++ [c])} : ℕ) : ℝ) / 2 ^ (n + 1) := by
  rw [probEnd, NyushiMath.card_filter_snoc]
  simp only [ofFn_snoc]

open Classical in
/-- n + 2 回目に A に到達する確率を，最初の n 回の列と最後の 2 回に分けて数える。 -/
theorem probEnd_succ_succ (E : List Coin → Prop) (n : ℕ) :
    probEnd E (n + 2) = ((∑ d : Coin, ∑ c : Coin, #{ω : Fin n → Coin |
      ReachesAtLast (List.ofFn ω ++ [c] ++ [d]) ∧ E (List.ofFn ω ++ [c] ++ [d])} : ℕ) : ℝ) /
        2 ^ (n + 2) := by
  rw [probEnd_succ]
  simp only [NyushiMath.card_filter_snoc, ofFn_snoc]

open Classical in
/-- 操作を 5 回行って A に到達する確率は 8/32 = 1/4：4 回の操作のあと (3, 2) にある 4 通りの
それぞれに，5 回目の表・裏の 2 通り。 -/
theorem probEnd_true_five : probEnd (fun _ ↦ True) 5 = 1 / 4 := by
  rw [probEnd_succ, Finset.sum_const_nat (m := 4) fun c _ ↦ ?_]
  · rw [Finset.card_univ, card_coin]
    norm_num
  · convert card_pos_eq_three_two using 3
    exact (and_iff_left trivial).trans (reachesAtLast_five List.length_ofFn c)

open Classical in
/-- 操作を 6 回行って A に到達する確率は 4/64 = 1/16：4 回の操作のあと (2, 2) にある 1 通りに，
5，6 回目の表・裏の 4 通り。 -/
theorem probEnd_true_six : probEnd (fun _ ↦ True) 6 = 1 / 16 := by
  rw [probEnd_succ_succ, Finset.sum_const_nat (m := 2) fun d _ ↦ ?_]
  · rw [Finset.card_univ, card_coin]
    norm_num
  rw [Finset.sum_const_nat (m := 1) fun c _ ↦ ?_]
  · rw [Finset.card_univ, card_coin]
  · convert card_pos_eq_two_two using 3
    exact (and_iff_left trivial).trans (reachesAtLast_six List.length_ofFn c d)

/-- 操作を 4 回行って A に到達し，その前に (2, 3) で止まる確率は 4/16（4 回の結果 16 通りを
書き出す）。 -/
theorem probEnd_stopsAt_four : probEnd (StopsAt (2, 3)) 4 = 4 / 16 := by
  have h : #{ω : Fin 4 → Coin | (pos (List.ofFn ω) = A ∧
      ∀ j : ℕ, j < 4 → pos ((List.ofFn ω).take j) ≠ A) ∧
        ∃ j : ℕ, j ≤ 4 ∧ pos ((List.ofFn ω).take j) = (2, 3)} = 4 := by
    decide
  rw [probEnd]
  convert congrArg (fun n : ℕ ↦ (n : ℝ) / 2 ^ 4) h using 4
  · ext ω
    simp [ReachesAtLast, StopsAt]
  · norm_num

/-- 操作を 4 回行って A に到達し，その前に (2, 3)，(3, 2) のいずれにも止まらない確率は 3/16
（4 回の結果 16 通りを書き出す）。 -/
theorem probEnd_neither_four :
    probEnd (fun l ↦ ¬StopsAt (2, 3) l ∧ ¬StopsAt (3, 2) l) 4 = 3 / 16 := by
  have h : #{ω : Fin 4 → Coin | (pos (List.ofFn ω) = A ∧
      ∀ j : ℕ, j < 4 → pos ((List.ofFn ω).take j) ≠ A) ∧
        ¬(∃ j : ℕ, j ≤ 4 ∧ pos ((List.ofFn ω).take j) = (2, 3)) ∧
        ¬(∃ j : ℕ, j ≤ 4 ∧ pos ((List.ofFn ω).take j) = (3, 2))} = 3 := by
    decide
  rw [probEnd]
  convert congrArg (fun n : ℕ ↦ (n : ℝ) / 2 ^ 4) h using 4
  · ext ω
    simp [ReachesAtLast, StopsAt]
  · norm_num

/-- 5 回目に A に到達するときは，4 回目のあとに (3, 2) に止まっている。 -/
theorem stopsAt_of_reachesAtLast_five {l : List Coin} (hl : l.length = 4) {c : Coin}
    (h : ReachesAtLast (l ++ [c])) : StopsAt (3, 2) (l ++ [c]) := by
  refine ⟨4, by simp [hl], ?_⟩
  rw [List.take_append_of_le_length hl.ge, ← hl, List.take_length]
  exact (reachesAtLast_five hl c).1 h

/-- 6 回目に A に到達するときは，5 回目のあとに (3, 2) か (2, 3) に止まっている（4 回目のあとの
(2, 2) から，表なら (3, 2)，裏なら (2, 3) に動く）。 -/
theorem stopsAt_of_reachesAtLast_six {l : List Coin} (hl : l.length = 4) {c d : Coin}
    (h : ReachesAtLast (l ++ [c] ++ [d])) :
    StopsAt (2, 3) (l ++ [c] ++ [d]) ∨ StopsAt (3, 2) (l ++ [c] ++ [d]) := by
  have h5 : (l ++ [c] ++ [d]).take 5 = l ++ [c] := by
    rw [List.take_append_of_le_length (by simp [hl])]
    exact List.take_of_length_le (by simp [hl])
  have hp : pos (l ++ [c]) = move (2, 2) c := by
    rw [pos_append_singleton, (reachesAtLast_six hl c d).1 h]
  have hlen : 5 ≤ (l ++ [c] ++ [d]).length := by simp [hl]
  cases c
  · exact .inr ⟨5, hlen, by rw [h5, hp]; decide⟩
  · exact .inl ⟨5, hlen, by rw [h5, hp]; decide⟩

open Classical in
/-- 5 回目に A に到達するときは (3, 2) に止まるので，(2, 3)，(3, 2) のいずれにも止まらずに 5 回目
に A に到達する確率は 0。 -/
theorem probEnd_neither_five :
    probEnd (fun l ↦ ¬StopsAt (2, 3) l ∧ ¬StopsAt (3, 2) l) 5 = 0 := by
  rw [probEnd_succ, Finset.sum_eq_zero fun c _ ↦ ?_]
  · simp
  rw [Finset.card_eq_zero]
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨h, -, hn⟩
  exact hn (stopsAt_of_reachesAtLast_five List.length_ofFn h)

open Classical in
/-- 6 回目に A に到達するときは (2, 3) か (3, 2) に止まるので，(2, 3)，(3, 2) のいずれにも止まらず
に 6 回目に A に到達する確率は 0。 -/
theorem probEnd_neither_six :
    probEnd (fun l ↦ ¬StopsAt (2, 3) l ∧ ¬StopsAt (3, 2) l) 6 = 0 := by
  rw [probEnd_succ_succ, Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_]
  · simp
  rw [Finset.card_eq_zero]
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨h, hn₁, hn₂⟩
  exact (stopsAt_of_reachesAtLast_six List.length_ofFn h).elim hn₁ hn₂

/-- 点 Q は確率 1 で A に到達する：k 回目に到達する確率の和は 1。 -/
theorem hasSum_probEnd_true : HasSum (probEnd fun _ ↦ True) 1 := by
  convert hasSum_probEnd fun _ ↦ True using 1
  rw [probEnd_true_four, probEnd_true_five, probEnd_true_six]
  norm_num

/-- (1) の対象：「操作 (*) を 4 回行って，点 Q が A に到達した」という条件の下で，点 Q が A に
到達する前に (2, 3) で止まる条件付き確率。 -/
noncomputable def condProb : ℝ :=
  probEnd (StopsAt (2, 3)) 4 / probEnd (fun _ ↦ True) 4

/-- (1) 操作 (*) を 4 回行って A に到達したという条件の下で，A に到達する前に (2, 3) で止まる
条件付き確率は 4/11。 -/
theorem part1 : condProb = 4 / 11 := by
  rw [condProb, probEnd_stopsAt_four, probEnd_true_four]
  norm_num

/-- (2) 点 Q が (2, 3)，(3, 2) のいずれにも止まらず A に到達する確率（k 回目に到達する場合の
確率の和）は 3/16。 -/
theorem part2 :
    HasSum (probEnd fun l ↦ ¬StopsAt (2, 3) l ∧ ¬StopsAt (3, 2) l) (3 / 16) := by
  convert hasSum_probEnd _ using 1
  rw [probEnd_neither_four, probEnd_neither_five, probEnd_neither_six]
  norm_num

/-- (3) A に到達するまでに行った操作 (*) の回数 N の期待値（ちょうど k 回目に到達する確率を
重みとする k の和）は 35/8。 -/
theorem part3 : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd (fun _ ↦ True) k) (35 / 8) := by
  have h : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd (fun _ ↦ True) k)
      (∑ k ∈ ({4, 5, 6} : Finset ℕ), (k : ℝ) * probEnd (fun _ ↦ True) k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by rw [probEnd_eq_zero _ hk, mul_zero]
  convert h using 1
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), probEnd_true_four,
    probEnd_true_five, probEnd_true_six]
  norm_num

end NyushiMath.YNU.Y2026.Humanities.Problem01
