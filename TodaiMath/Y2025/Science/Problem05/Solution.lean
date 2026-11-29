module

public import Mathlib

/-!
# 2025年度入試 理科 第5問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Science/Problem05/README.md)

札の並びは左から順に数字を並べたリストで表す。
-/

@[expose] public section

namespace TodaiMath.Y2025.Science.Problem05

/-- 操作 (T_i)：左から i 番目の札の数字が (i + 1) 番目より大きければ入れかえる。 -/
def T : ℕ → List ℕ → List ℕ
  | 1, x :: y :: l => if x > y then y :: x :: l else x :: y :: l
  | i + 2, x :: l => x :: T (i + 1) l
  | _, l => l

/-- (T_1), (T_2), …, (T_{n-1}) を順に行い，続けて (T_{n-1}), …, (T_2), (T_1) を順に行う。 -/
def operate (n : ℕ) (l : List ℕ) : List ℕ :=
  let forward := List.range' 1 (n - 1)
  forward.reverse.foldl (fun l i ↦ T i l) (forward.foldl (fun l i ↦ T i l) l)

/-- 最初の並び A は 1, …, n の並べかえであり，操作の後に 1, 2, …, n と小さい順に並ぶ。 -/
def Sorts (n : ℕ) (A : List ℕ) : Prop :=
  A.Perm (List.range' 1 n) ∧ operate n A = List.range' 1 n

/-- 最初の状態としてありうる並び方の総数 c_n。 -/
noncomputable def c (n : ℕ) : ℕ := {A | Sorts n A}.ncard

/-- (1) A₁ と A₂ のうち少なくとも一方は2以下。 -/
theorem part1 (n : ℕ) (x y : ℕ) (l : List ℕ) (h : Sorts n (x :: y :: l)) : x ≤ 2 ∨ y ≤ 2 := by
  sorry

/-- (2) n ≥ 4 のとき c_n = 4c_{n-1} - 2c_{n-2}。 -/
theorem part2 (n : ℕ) (hn : 4 ≤ n) : (c n : ℤ) = 4 * c (n - 1) - 2 * c (n - 2) := by
  sorry

end TodaiMath.Y2025.Science.Problem05
