module

public import Mathlib

/-!
# 九州大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem03/README.md)

同じ色の玉も区別し，10 個の玉を `Ball = Fin 5 ⊕ Fin 3 ⊕ Fin 2`（赤玉 5 個，白玉 3 個，青玉 2 個）
で表す。玉を 1 個ずつすべて取り出して取り出した順に並べた並びは，左から i 番目（i = 0, 1, …, 9）
の玉への対応 `σ : Fin 10 ≃ Ball` で表し，10! 通りの並びはどれも同様に確からしいとする。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem03

open Finset

/-- 玉の色：赤，白，青。 -/
inductive Color
  | red | white | blue
  deriving DecidableEq

/-- 袋の中の 10 個の玉：赤玉 5 個（`Fin 5`），白玉 3 個（`Fin 3`），青玉 2 個（`Fin 2`）。
同じ色の玉も区別する。 -/
abbrev Ball := Fin 5 ⊕ Fin 3 ⊕ Fin 2

/-- 玉の色：`Fin 5` の玉は赤，`Fin 3` の玉は白，`Fin 2` の玉は青。 -/
def color : Ball → Color
  | .inl _ => .red
  | .inr (.inl _) => .white
  | .inr (.inr _) => .blue

/-- 玉の並び：玉を 1 個ずつすべて取り出し，取り出した順に左から一列に並べたもの。左から i 番目
（i = 0, 1, …, 9）の玉が `σ i`（10 個の玉をすべて 1 回ずつ並べる）。 -/
abbrev Arrangement := Fin 10 ≃ Ball

/-- 事象 E の確率：10! 通りの並び σ（どれも同様に確からしい）のうち E を満たすものの割合。 -/
def prob (E : Arrangement → Prop) [DecidablePred E] : ℚ :=
  #{σ | E σ} / Fintype.card Arrangement

/-- 赤玉が連続して 5 個並ぶ：左から i 番目から i + 4 番目までの 5 個がすべて赤玉となる i がある。 -/
def RedRun (σ : Arrangement) : Prop :=
  ∃ i : Fin 10, i.val + 5 ≤ 10 ∧
    ∀ j : Fin 10, i.val ≤ j.val → j.val < i.val + 5 → color (σ j) = .red

/-- 赤玉が両端にある：左端（0 番目）と右端（9 番目）の玉がともに赤玉。 -/
def RedEnds (σ : Arrangement) : Prop :=
  color (σ 0) = .red ∧ color (σ 9) = .red

/-- 青玉が隣り合わない：隣り合う 2 つの位置（i 番目と i + 1 番目）の玉がともに青玉となることは
ない。 -/
def BlueApart (σ : Arrangement) : Prop :=
  ∀ i j : Fin 10, j.val = i.val + 1 → ¬(color (σ i) = .blue ∧ color (σ j) = .blue)

instance : DecidablePred RedRun := fun _ ↦ by unfold RedRun; infer_instance

instance : DecidablePred RedEnds := fun _ ↦ by unfold RedEnds; infer_instance

instance : DecidablePred BlueApart := fun _ ↦ by unfold BlueApart; infer_instance

/-- (3) の対象：青玉が隣り合わないという条件のもとで，赤玉が連続して 5 個並ぶ条件付き確率。 -/
def condProb : ℚ :=
  prob (fun σ ↦ BlueApart σ ∧ RedRun σ) / prob BlueApart

/-- (1) 赤玉が連続して 5 個並ぶ確率は 1/42。 -/
theorem part1 : prob RedRun = 1 / 42 := by
  sorry

/-- (2) 赤玉が両端にあり，かつ青玉が隣り合わない確率は 1/6。 -/
theorem part2 : prob (fun σ ↦ RedEnds σ ∧ BlueApart σ) = 1 / 6 := by
  sorry

/-- (3) 青玉が隣り合わないという条件のもとで，赤玉が連続して 5 個並ぶ条件付き確率は 5/252。 -/
theorem part3 : condProb = 5 / 252 := by
  sorry

end NyushiMath.Kyushu.Y2026.LateScience.Problem03
