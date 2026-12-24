module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Medicine/Problem02/README.md)

同じ色の玉も区別し，6 個の玉を `Ball = Fin 3 ⊕ Fin 3`（赤玉 3 個，白玉 3 個），袋の中の玉の全体を
`B : Finset Ball` で表す。操作 T で取り出した玉の列を `l : List Ball`（先頭が 1 回目）で表し，その
確率は各回の取り出し方の確率（袋の中の玉はどれも同様に確からしい）の積とする。操作 T を n 回施す
ときの確率・期待値は，n 回の列 `ω : Fin n → Ball` についての和で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Medicine.Problem02

open Finset

/-! ### 操作 T -/

/-- 用意されている 6 個の玉：赤玉 3 個（`.inl`），白玉 3 個（`.inr`）。同じ色の玉も区別する。 -/
abbrev Ball := Fin 3 ⊕ Fin 3

/-- 袋の中に入っている白玉の個数。 -/
def whites (B : Finset Ball) : ℕ := #{x ∈ B | x.isRight}

/-- 袋 B から玉を 1 個無作為に取り出すとき，それが玉 x である確率：x が袋の中にあれば
1/（袋の中の玉の個数），なければ 0。 -/
def drawProb (B : Finset Ball) (x : Ball) : ℚ := if x ∈ B then 1 / #B else 0

/-- 袋 B から玉 x を取り出したときの操作 T の後の袋：x が赤玉であれば袋に戻すので B のまま，
白玉であれば袋に戻さないので B から x を除いたもの。 -/
def after (B : Finset Ball) : Ball → Finset Ball
  | .inl _ => B
  | .inr w => B.erase (.inr w)

/-- 袋 B から始めて操作 T をくり返し，玉を列 l の順に取り出す確率：各回の取り出す確率の積。 -/
def pathProb : Finset Ball → List Ball → ℚ
  | _, [] => 1
  | B, x :: l => drawProb B x * pathProb (after B x) l

/-- 赤玉 3 個と白玉 3 個が袋に入った状態（6 個の玉すべて）から始めて，操作 T で玉を列 l の順に
取り出し終えたときの袋。 -/
def bag (l : List Ball) : Finset Ball := l.foldl after univ

/-- 赤玉 3 個と白玉 3 個が袋に入った状態から始めて操作 T を n 回施すとき，取り出した玉の列で定まる
値 f の期待値：（値）×（その列の確率）の和。 -/
def expectation (n : ℕ) (f : List Ball → ℚ) : ℚ :=
  ∑ ω : Fin n → Ball, f (List.ofFn ω) * pathProb univ (List.ofFn ω)

/-- 値 f の分散：f の期待値を m とするときの (f - m)² の期待値。 -/
def variance (n : ℕ) (f : List Ball → ℚ) : ℚ :=
  expectation n fun l ↦ (f l - expectation n f) ^ 2

/-- 赤玉 3 個と白玉 3 個が袋に入った状態から始めて操作 T を n 回施し終えたとき，袋の中に入っている
白玉の個数が k 個である確率：そうなる玉の列の確率の和。 -/
def probWhites (n k : ℕ) : ℚ :=
  ∑ ω : Fin n → Ball with whites (bag (List.ofFn ω)) = k, pathProb univ (List.ofFn ω)

/-- a_n：操作 T を n 回施し終えたとき，袋の中の白玉が 3 個である確率。 -/
def a (n : ℕ) : ℚ := probWhites n 3

/-- b_n：操作 T を n 回施し終えたとき，袋の中の白玉が 2 個である確率。 -/
def b (n : ℕ) : ℚ := probWhites n 2

/-- c_n：操作 T を n 回施し終えたとき，袋の中の白玉が 1 個である確率。 -/
def c (n : ℕ) : ℚ := probWhites n 1

/-! ### ゲーム T -/

/-- X_n：玉を列 l（長さ n）の順に取り出したときの，1 回目から n 回目までに得た点の合計。
k 回目のゲーム T では，操作 T を施した結果（最初の k 回を終えたとき），白玉が 3 個袋に入っている
場合に限り 1 点を得る。 -/
def X (l : List Ball) : ℕ := ∑ k ∈ Icc 1 l.length, if whites (bag (l.take k)) = 3 then 1 else 0

/-- Y_n = 2^(X_n)。 -/
def Y (l : List Ball) : ℚ := 2 ^ X l

/-! ### 主定理 -/

/-- (1) (あ) 1/2，(い) 1/2，(う) 3/5，(え) 2/5，(お) 3/4，(か) (1/2)^n，
(き) 5，(く) 3/5，(け) 1/2，(こ) 4，(さ) 3/4，(し) -2，(す) 3/5，(せ) 1/2。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    (a (n + 1) = 1 / 2 * a n ∧
      b (n + 1) = 1 / 2 * a n + 3 / 5 * b n ∧
      c (n + 1) = 2 / 5 * b n + 3 / 4 * c n) ∧
    a n = (1 / 2) ^ n ∧
      b n = 5 * ((3 / 5) ^ n - (1 / 2) ^ n) ∧
      c n = 4 * ((3 / 4) ^ (n - 1) + -2 * (3 / 5) ^ (n - 1) + (1 / 2) ^ (n - 1)) := by
  sorry

/-- (2) Y_n の期待値は (そ) n/2 + 1，分散は 3・2^(n - 1) - n²/4 - n - 3/2
（(た) 3，(ち) -1/4，(つ) -1，(て) -3/2）。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    expectation n Y = n / 2 + 1 ∧
      variance n Y = 3 * 2 ^ (n - 1) + -1 / 4 * n ^ 2 + -1 * n + -3 / 2 := by
  sorry

end NyushiMath.Keio.Y2025.Medicine.Problem02
