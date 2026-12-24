module

public import Mathlib

/-!
# 東京慈恵会医科大学 2026年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2026/Medicine/Problem01/README.md)

袋 A，B から 1 回の操作で取り出した玉の組を `d : Ball × Ball`（第 1 成分が A の玉，第 2 成分が B の
玉），その列を `l : List (Ball × Ball)`（先頭が 1 回目）で表し，列の確率は各回の取り出し方の確率
（どの取り出し方も同様に確からしい）の積とする。操作を n 回行うときの確率は，n 回の列
`ω : Fin n → Ball × Ball` についての和で表す。
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2026.Medicine.Problem01

open Finset

/-- 1 つの袋に入っている 3 個の玉。 -/
abbrev Ball := Fin 3

/-- 玉に書かれた数：3 個の玉に 1，2，3 がひとつずつ書かれている。 -/
def number (x : Ball) : ℤ := x.val + 1

/-- 袋 A，B の中の玉の全体の組。 -/
abbrev Bags := Finset Ball × Finset Ball

/-- 袋 A，B から玉を 1 個ずつ取り出すとき，それが組 d である確率：d の玉がそれぞれの袋の中にあれば
1/（取り出し方の総数），なければ 0。 -/
def drawProb (s : Bags) (d : Ball × Ball) : ℚ :=
  if d ∈ s.1 ×ˢ s.2 then 1 / #(s.1 ×ˢ s.2) else 0

/-- 袋の状態 s から組 d を取り出したときの操作の後の状態：書かれた数の差の絶対値が 1 であるときは
それらの玉を取り除き，そうでないときはもとの袋に戻すので s のまま。 -/
def after (s : Bags) (d : Ball × Ball) : Bags :=
  if |number d.1 - number d.2| = 1 then (s.1.erase d.1, s.2.erase d.2) else s

/-- 袋の状態 s から始めて操作を繰り返し，玉の組を列 l の順に取り出す確率：各回の取り出す確率の
積。 -/
def pathProb : Bags → List (Ball × Ball) → ℚ
  | _, [] => 1
  | s, d :: l => drawProb s d * pathProb (after s d) l

/-- 袋 A，B に 3 個の玉がすべて入った状態から始めて，玉の組を列 l の順に取り出し終えたときの袋の
状態。 -/
def bags (l : List (Ball × Ball)) : Bags := l.foldl after (univ, univ)

/-- n 回目の操作を終えたとき，袋の中に玉がちょうど k 個ずつ残っている確率：そうなる n 回の列の確率の
和。 -/
def probRemain (n k : ℕ) : ℚ :=
  ∑ ω : Fin n → Ball × Ball with
    #(bags (List.ofFn ω)).1 = k ∧ #(bags (List.ofFn ω)).2 = k, pathProb (univ, univ) (List.ofFn ω)

/-- (ア) 2 回目の操作を終えたとき，玉がちょうど 1 個ずつ残っている確率は 2/9，(イ) 3 回目の操作を
終えたとき，玉がちょうど 2 個ずつ残っている確率は 271/729。 -/
theorem main : probRemain 2 1 = 2 / 9 ∧ probRemain 3 2 = 271 / 729 := by
  sorry

end NyushiMath.Jikei.Y2026.Medicine.Problem01
