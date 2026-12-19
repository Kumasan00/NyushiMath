module

public import Mathlib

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

/-- 点 Q は確率 1 で A に到達する：k 回目に到達する確率の和は 1。 -/
theorem hasSum_probEnd_true : HasSum (probEnd fun _ ↦ True) 1 := by
  sorry

/-- (1) の対象：「操作 (*) を 4 回行って，点 Q が A に到達した」という条件の下で，点 Q が A に
到達する前に (2, 3) で止まる条件付き確率。 -/
noncomputable def condProb : ℝ :=
  probEnd (StopsAt (2, 3)) 4 / probEnd (fun _ ↦ True) 4

/-- (1) 操作 (*) を 4 回行って A に到達したという条件の下で，A に到達する前に (2, 3) で止まる
条件付き確率は 4/11。 -/
theorem part1 : condProb = 4 / 11 := by
  sorry

/-- (2) 点 Q が (2, 3)，(3, 2) のいずれにも止まらず A に到達する確率（k 回目に到達する場合の
確率の和）は 3/16。 -/
theorem part2 :
    HasSum (probEnd fun l ↦ ¬StopsAt (2, 3) l ∧ ¬StopsAt (3, 2) l) (3 / 16) := by
  sorry

/-- (3) A に到達するまでに行った操作 (*) の回数 N の期待値（ちょうど k 回目に到達する確率を
重みとする k の和）は 35/8。 -/
theorem part3 : HasSum (fun k : ℕ ↦ (k : ℝ) * probEnd (fun _ ↦ True) k) (35 / 8) := by
  sorry

end NyushiMath.YNU.Y2026.Humanities.Problem01
