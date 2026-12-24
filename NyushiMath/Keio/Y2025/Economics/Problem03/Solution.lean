module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 経済学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem03/README.md)

2 枚の硬貨を区別し，試行を n 回行った結果を `ω : Fin n → Coin × Coin`（`ω i` が i + 1 回目の
試行での 2 枚の表裏）で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem03

open Finset

/-- 硬貨 1 枚を投げた結果：表（`heads`）または裏（`tails`）。 -/
inductive Coin
  | heads
  | tails
  deriving DecidableEq, Fintype

/-- 1 回の試行による点 P の移動：点 (x, y) から，(A) 表が 2 枚出れば (x + 1, y + √3) に，
(B) 裏が 2 枚出れば (x + 1, y - √3) に，(C) 表と裏が 1 枚ずつ出れば (x - 2, y) に移動する。 -/
noncomputable def move : ℝ × ℝ → Coin × Coin → ℝ × ℝ
  | (x, y), (.heads, .heads) => (x + 1, y + √3)
  | (x, y), (.tails, .tails) => (x + 1, y - √3)
  | (x, y), (.heads, .tails) | (x, y), (.tails, .heads) => (x - 2, y)

/-- 問題文の例：点 P が (1, √3) にあるとき，裏が 2 枚出れば，点 P は (2, 0) に移動する。 -/
theorem move_example : move (1, √3) (.tails, .tails) = (2, 0) := by
  simp only [move, sub_self, Prod.mk.injEq, and_true]
  norm_num

/-- 原点。 -/
def O : ℝ × ℝ := (0, 0)

/-- 1 回目の試行前に原点にある点 P の，試行の結果が ω のときの t 回目の試行後の位置（t ≤ n）：
原点から，最初の t 回の結果のとおりに順に移動した点。 -/
noncomputable def pos {n : ℕ} (ω : Fin n → Coin × Coin) (t : ℕ) : ℝ × ℝ :=
  ((List.ofFn ω).take t).foldl move O

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 円 x² + y² = 4。 -/
def circle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 4}

open scoped Classical in
/-- 事象 E の確率：試行を n 回行った 4ⁿ 通りの結果 ω（どれも同様に確からしい）のうち E を満たす
ものの割合。 -/
noncomputable def prob (n : ℕ) (E : (Fin n → Coin × Coin) → Prop) : ℚ := #{ω | E ω} / 4 ^ n

/-- (4) の対象：点 P が 5 回目の試行後に x 軸上にあるとき，8 回目の試行後に円 x² + y² = 4 上にある
条件付き確率。 -/
noncomputable def condProb : ℚ :=
  prob 8 (fun ω ↦ pos ω 5 ∈ xAxis ∧ pos ω 8 ∈ circle) / prob 8 (fun ω ↦ pos ω 5 ∈ xAxis)

/-- (1) (45)/(46)(47) 点 P が 3 回目の試行後に原点にある確率は 3/16。 -/
theorem part1 : prob 3 (fun ω ↦ pos ω 3 = O) = 3 / 16 := by
  sorry

/-- (2) (48)/(49) 点 P が 3 回目の試行後に y 軸上にある確率は 3/8。 -/
theorem part2 : prob 3 (fun ω ↦ pos ω 3 ∈ yAxis) = 3 / 8 := by
  sorry

/-- (3) (50)(51)/(52)(53)(54) 点 P が 5 回目の試行後に x 軸上にある確率は 63/256。 -/
theorem part3 : prob 5 (fun ω ↦ pos ω 5 ∈ xAxis) = 63 / 256 := by
  sorry

/-- (4) (55)(56)/(57)(58)(59) 点 P が 5 回目の試行後に x 軸上にあるとき，8 回目の試行後に円
x² + y² = 4 上にある条件付き確率は 65/336。 -/
theorem part4 : condProb = 65 / 336 := by
  sorry

end NyushiMath.Keio.Y2025.Economics.Problem03
