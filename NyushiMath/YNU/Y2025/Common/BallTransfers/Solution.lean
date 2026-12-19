module

public import Mathlib

/-!
# 袋の間で移動する玉（横浜国立大学 2025年度入試 後期 理系 第2問・後期 文系 第3問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Common/BallTransfers/README.md)

2 つの袋を袋 0，袋 1 とし，どの玉がどの袋に入っているかを `s : Ball → Fin 2` で表す。
操作 (*) で取り出した玉の列を `l : List Ball`（先頭が 1 回目）で表し，その確率は各回の
取り出し方の確率（玉が 2 つ入っている袋の玉なら 1/2，そうでなければ 0）の積とする。
繰り返しがちょうど k 回目で終了する確率は，k 回の列 `ω : Fin k → Ball` についての和で表し，
繰り返しを終了したときに事象が起きている確率は，その k = 0, 1, 2, … についての和とする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Common.BallTransfers

open Finset

/-- 玉：黒い玉，白い玉，赤い玉が 1 つずつ。 -/
inductive Ball
  | black
  | white
  | red
  deriving DecidableEq, Fintype

/-- はじめの状態：袋 0 に黒い玉と白い玉，袋 1 に赤い玉が入っている。 -/
def init : Ball → Fin 2
  | .black => 0
  | .white => 0
  | .red => 1

/-- 状態 s で玉 c を取り出す確率：c が玉が 2 つ入っている袋にあれば（袋の中のどちらの玉も
取り出される確率は 1/2），1/2。玉が 1 つの袋からは取り出さないので，そうでなければ 0。 -/
noncomputable def drawProb (s : Ball → Fin 2) (c : Ball) : ℝ :=
  if #{d | s d = s c} = 2 then 1 / 2 else 0

/-- 状態 s で取り出した玉 c を，取り出した袋 s c とは別の袋 1 - s c（袋 0 なら袋 1，袋 1 なら
袋 0）に入れたあとの状態。 -/
def move (s : Ball → Fin 2) (c : Ball) : Ball → Fin 2 :=
  Function.update s c (1 - s c)

/-- 状態 s から操作 (*) を続けて行い，玉を列 l の順に取り出す確率：各回の取り出す確率の積。 -/
noncomputable def pathProb : (Ball → Fin 2) → List Ball → ℝ
  | _, [] => 1
  | s, c :: l => drawProb s c * pathProb (move s c) l

/-- 取り出した玉の列 l（先頭が 1 回目）の時点で終了の条件を満たす：最後の 2 回に同じ色の玉が
連続で取り出されたか，同じ色の玉が通算で m 回取り出された。 -/
def Stops (m : ℕ) (l : List Ball) : Prop :=
  (∃ c, [c, c] <:+ l) ∨ ∃ c, l.count c = m

/-- 列 l の最後の回で繰り返しを終了する：l の時点で初めて終了の条件を満たす。すなわち，l の時点で
条件を満たし，それより前の各時点（最初の j 回（j < l の長さ）の時点）では満たさない。 -/
def EndsAtLast (m : ℕ) (l : List Ball) : Prop :=
  Stops m l ∧ ∀ j < l.length, ¬Stops m (l.take j)

open Classical in
/-- 操作 (*) をちょうど k 回繰り返した時点で繰り返しが終了し，かつ，取り出した玉の列が事象 E を
満たす確率：そのような k 回の列の確率の和。 -/
noncomputable def probEnd (m : ℕ) (E : List Ball → Prop) (k : ℕ) : ℝ :=
  ∑ ω : Fin k → Ball with EndsAtLast m (List.ofFn ω) ∧ E (List.ofFn ω), pathProb init (List.ofFn ω)

/-- 最後に玉 c が取り出される：取り出した玉の列 l の最後が c。 -/
def LastIs (c : Ball) (l : List Ball) : Prop := l.getLast? = some c

/-- どの玉も 2 回連続で袋から取り出されない：取り出した玉の列 l に，同じ玉が 2 回続く部分がない。 -/
def NoRepeat (l : List Ball) : Prop := ∀ c, ¬[c, c] <:+: l

/-- (1) 操作 (*) を 3 回繰り返した時点で繰り返しが終了し，かつ，最後に赤い玉が取り出される確率は
1/4。 -/
theorem part1 (m : ℕ) (hm : 3 ≤ m) : probEnd m (LastIs .red) 3 = 1 / 4 := by
  sorry

/-- (2) 操作 (*) を 6 回繰り返した時点で繰り返しが終了し，かつ，最後に赤い玉が取り出される確率は
1/32。 -/
theorem part2 (m : ℕ) (hm : 3 ≤ m) : probEnd m (LastIs .red) 6 = 1 / 32 := by
  sorry

/-- (3) 「どの玉も 2 回連続で袋から取り出されない」という条件のもとで，最後に黒い玉が取り出されて
繰り返しが終了する条件付き確率は 1/2：繰り返しを終了したときに，その条件が成り立ち最後に黒い玉が
取り出されている確率 p と，その条件が成り立つ確率 q（≠ 0）について p/q = 1/2。 -/
theorem part3 (m : ℕ) (hm : 3 ≤ m) :
    ∃ p q, HasSum (probEnd m fun l ↦ NoRepeat l ∧ LastIs .black l) p ∧
      HasSum (probEnd m NoRepeat) q ∧ q ≠ 0 ∧ p / q = 1 / 2 := by
  sorry

/-- (4) 最後に赤い玉が取り出されて繰り返しが終了する確率は (2/7)(1 - (1/8)^(m-1))。 -/
theorem part4 (m : ℕ) (hm : 3 ≤ m) :
    HasSum (probEnd m (LastIs .red)) (2 / 7 * (1 - (1 / 8) ^ (m - 1))) := by
  sorry

/-- (5) 最後に黒い玉が取り出されて繰り返しが終了する確率と，最後に白い玉が取り出されて繰り返しが
終了する確率は，どちらも 5/14 + (1/7)(1/8)^(m-1)。 -/
theorem part5 (m : ℕ) (hm : 3 ≤ m) :
    HasSum (probEnd m (LastIs .black)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) ∧
      HasSum (probEnd m (LastIs .white)) (5 / 14 + 1 / 7 * (1 / 8) ^ (m - 1)) := by
  sorry

end NyushiMath.YNU.Y2025.Common.BallTransfers
