module

public import Mathlib

/-!
# 一橋大学 2025年度入試 文系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem05/README.md)

5 点を型 `Pt` の値で，線分を両端の組 `Sym2 Pt` で表す。点の列 P_1, …, P_n は
`P : Fin n → Pt` で持ち，P_k を `pt P k` と書く。P_1, …, P_n が列 P になる確率は，
P_1 = A のとき，各 k = 1, …, n - 1 について P_k を端点とする線分から線分 P_k P_{k+1} を
えらぶ確率を掛け合わせたもの（P_1 ≠ A の列は考えない）。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem05

open Finset

/-- 5 点 A, B, C, D, E。 -/
inductive Pt
  | A | B | C | D | E
  deriving DecidableEq

open Pt

instance : Fintype Pt := ⟨{A, B, C, D, E}, by intro x; cases x <;> decide⟩

/-- 図の 5 本の線分 AB, BC, BD, CE, DE。 -/
def segs : Finset (Sym2 Pt) := {s(A, B), s(B, C), s(B, D), s(C, E), s(D, E)}

/-- P_k = x のとき P_{k+1} = y となる確率：x を端点とする線分からひとつ無作為にえらんだものが
線分 xy である確率（xy が線分でなければ 0）。 -/
def move (x y : Pt) : ℚ :=
  if s(x, y) ∈ segs then 1 / #{e ∈ segs | x ∈ e} else 0

/-- 点の列 P の k 番目の点 P_k（1 ≤ k ≤ n）。範囲外の k では A とするが，使われない。 -/
def pt {n : ℕ} (P : Fin n → Pt) (k : ℕ) : Pt :=
  if h : 1 ≤ k ∧ k ≤ n then P ⟨k - 1, by omega⟩ else A

/-- P_1 = A から始めて P_1, …, P_n が列 P になる確率：k = 1, …, n - 1 について P_k から
P_{k+1} に移る確率の積。 -/
def weight {n : ℕ} (P : Fin n → Pt) : ℚ :=
  ∏ k ∈ Ico 1 n, move (pt P k) (pt P (k + 1))

/-- P_1, …, P_n が事象 S を満たす確率：P_1 = A で S を満たす列 P の確率の和。 -/
def prob (n : ℕ) (S : (Fin n → Pt) → Prop) [DecidablePred S] : ℚ :=
  ∑ P : Fin n → Pt with pt P 1 = A ∧ S P, weight P

/-- (1) の対象 p_n：P_n が A または B である確率。 -/
def p (n : ℕ) : ℚ := prob n fun P ↦ pt P n = A ∨ pt P n = B

/-- (2) の対象 q_n：P_n が A または B であるとき，k = 1, 2, …, n のいずれに対しても
P_k = E とはならない条件付き確率。 -/
def q (n : ℕ) : ℚ :=
  prob n (fun P ↦ (pt P n = A ∨ pt P n = B) ∧ ∀ k ∈ Icc (1 : ℕ) n, pt P k ≠ E) /
    prob n (fun P ↦ pt P n = A ∨ pt P n = B)

/-- (1) p_n は，n が奇数なら 1/5 + (4/5)(1/6)^((n-1)/2)，偶数なら 3/5 + (2/5)(1/6)^((n-2)/2)。 -/
theorem part1 (n : ℕ) (hn : 1 ≤ n) :
    (Odd n → p n = 1 / 5 + 4 / 5 * (1 / 6) ^ ((n - 1) / 2)) ∧
      (Even n → p n = 3 / 5 + 2 / 5 * (1 / 6) ^ ((n - 2) / 2)) := by
  sorry

/-- (2) q_n は，n = 1 なら 1，n が 3 以上の奇数なら 5·2^(n-2)/(6^((n-1)/2) + 4)，
偶数なら 5·2^(n-2)/(3·6^((n-2)/2) + 2)。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    (n = 1 → q n = 1) ∧
      (3 ≤ n → Odd n → q n = 5 * 2 ^ (n - 2) / (6 ^ ((n - 1) / 2) + 4)) ∧
      (Even n → q n = 5 * 2 ^ (n - 2) / (3 * 6 ^ ((n - 2) / 2) + 2)) := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem05
