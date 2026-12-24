module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Medicine/Problem02/README.md)

同じ色の玉も区別し，6 個の玉を `Ball = Fin 4 ⊕ Fin 2`（赤玉 4 個，白玉 2 個），袋の中の玉の全体を
`B : Finset Ball` で表す。操作 T で同時に取り出した 2 個の玉の組を `s : Finset Ball`，その列を
`l : List (Finset Ball)`（先頭が 1 回目）で表し，列の確率は各回の取り出し方の確率（袋の中の玉から
2 個を選ぶ組はどれも同様に確からしい）の積とする。操作 T を n 回施すときの確率・期待値は，n 回の列
`ω : Fin n → Finset Ball` についての和で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Medicine.Problem02

open Finset

/-! ### 操作 T -/

/-- 用意されている 6 個の玉：赤玉 4 個（`.inl`），白玉 2 個（`.inr`）。同じ色の玉も区別する。 -/
abbrev Ball := Fin 4 ⊕ Fin 2

/-- 袋の中に入っている赤玉の個数。 -/
def reds (B : Finset Ball) : ℕ := #{x ∈ B | x.isLeft}

/-- 袋 B から玉を 2 個同時に取り出すとき，それが組 s である確率：s が袋の中の玉 2 個の組であれば
1/（袋の中の玉 2 個の組の総数），そうでなければ 0。 -/
def drawProb (B s : Finset Ball) : ℚ :=
  if s ∈ B.powersetCard 2 then 1 / #(B.powersetCard 2) else 0

/-- 袋 B から組 s を取り出したときの操作 T の後の袋：s が 2 個とも赤玉である場合には袋に戻さない
ので B から s を除いたもの，それ以外の場合には 2 個とも袋に戻すので B のまま。 -/
def after (B s : Finset Ball) : Finset Ball := if ∀ x ∈ s, x.isLeft then B \ s else B

/-- 袋 B から始めて操作 T をくり返し，玉の組を列 l の順に取り出す確率：各回の取り出す確率の積。 -/
def pathProb : Finset Ball → List (Finset Ball) → ℚ
  | _, [] => 1
  | B, s :: l => drawProb B s * pathProb (after B s) l

/-- 赤玉 4 個と白玉 2 個が袋に入った状態（6 個の玉すべて）から始めて，操作 T で玉の組を列 l の順に
取り出し終えたときの袋。 -/
def bag (l : List (Finset Ball)) : Finset Ball := l.foldl after univ

/-- 赤玉 4 個と白玉 2 個が袋に入った状態から始めて操作 T を n 回施すとき，取り出した玉の組の列に
ついての条件 A が成り立つ確率：A を満たす列の確率の和。 -/
def prob (n : ℕ) (A : List (Finset Ball) → Prop) [DecidablePred A] : ℚ :=
  ∑ ω : Fin n → Finset Ball with A (List.ofFn ω), pathProb univ (List.ofFn ω)

/-- 赤玉 4 個と白玉 2 個が袋に入った状態から始めて操作 T を n 回施すとき，取り出した玉の組の列で
定まる値 f の期待値：（値）×（その列の確率）の和。 -/
def expectation (n : ℕ) (f : List (Finset Ball) → ℚ) : ℚ :=
  ∑ ω : Fin n → Finset Ball, f (List.ofFn ω) * pathProb univ (List.ofFn ω)

/-- 値 f の分散：f の期待値を m とするときの (f - m)² の期待値。 -/
def variance (n : ℕ) (f : List (Finset Ball) → ℚ) : ℚ :=
  expectation n fun l ↦ (f l - expectation n f) ^ 2

/-- a_n：玉の組を列 l（長さ n）の順に取り出し終えたときに，袋に入っている赤玉の個数。 -/
def a (l : List (Finset Ball)) : ℕ := reds (bag l)

/-- p_n：a_n = 4 である確率。 -/
def p (n : ℕ) : ℚ := prob n fun l ↦ a l = 4

/-- q_n：a_n = 2 である確率。 -/
def q (n : ℕ) : ℚ := prob n fun l ↦ a l = 2

/-- 玉の組を列 l の順に取り出すとき，操作 T を n 回施し終えたときに初めて袋の中の赤玉が 0 個に
なる：最初の n 回を終えたときに 0 個で，それより前には 0 個でない。 -/
abbrev FirstZero (l : List (Finset Ball)) (n : ℕ) : Prop :=
  a (l.take n) = 0 ∧ ∀ k < n, a (l.take k) ≠ 0

/-! ### 確率変数とゲーム -/

/-- X_n：a_n = 4 のとき 6，a_n = 2 のとき 3.5，a_n = 0 のとき 0（a_n の値は 4，2，0 のどれか）。 -/
def X (l : List (Finset Ball)) : ℚ := if a l = 4 then 6 else if a l = 2 then 3.5 else 0

/-- (3) のゲームで，玉の組を列 l（長さ N）の順に取り出したときの得点：N 回施し終えたときに赤玉が
1 個以上入っている場合は 0 点。そうでない場合は，n 回（1 ≤ n ≤ N）施し終えたときに初めて赤玉が
0 個になったとして 2^(N - n) 点（そのような n はただ 1 つなので，n についての和で書く）。 -/
def score (l : List (Finset Ball)) : ℚ :=
  if 1 ≤ a l then 0
  else ∑ n ∈ Icc 1 l.length with FirstZero l n, 2 ^ (l.length - n)

/-! ### 主定理 -/

/-- (1) (あ) 3/5，(い) 2/5，(う) 5/6，(え) (3/5)^n，(お) 12/7，(か) 5/6，(き) 3/5。
n 回施し終えたときに初めて赤玉が 0 個になる確率は (く) (2/7){(5/6)^(n - 1) - (3/5)^(n - 1)}。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    (p (n + 1) = 3 / 5 * p n ∧ q (n + 1) = 2 / 5 * p n + 5 / 6 * q n) ∧
    (p n = (3 / 5) ^ n ∧ q n = 12 / 7 * ((5 / 6) ^ n - (3 / 5) ^ n)) ∧
    prob n (fun l ↦ FirstZero l n) = 2 / 7 * ((5 / 6) ^ (n - 1) - (3 / 5) ^ (n - 1)) := by
  sorry

/-- (2) X_n の期待値は (け) 6(5/6)^n，分散は 3{7(5/6)^n - 12(25/36)^n + 5(3/5)^n}
（(こ) 7，(さ) 5/6，(し) -12，(す) 25/36，(せ) 5，(そ) 3/5）。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    expectation n X = 6 * (5 / 6) ^ n ∧
      variance n X = 3 * (7 * (5 / 6) ^ n + -12 * (25 / 36) ^ n + 5 * (3 / 5) ^ n) := by
  sorry

/-- (3) 得点の期待値は (2/49){2^N - 6(5/6)^N + 5(3/5)^N}
（(た) 2/49，(ち) 2，(つ) -6，(て) 5/6，(と) 5，(な) 3/5）。 -/
theorem part3 (N : ℕ) (hN : 1 ≤ N) :
    expectation N score = 2 / 49 * (2 ^ N + -6 * (5 / 6) ^ N + 5 * (3 / 5) ^ N) := by
  sorry

end NyushiMath.Keio.Y2026.Medicine.Problem02
