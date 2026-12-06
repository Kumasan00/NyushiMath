module

public import Mathlib

/-!
# 円盤の扇形の塗り分け（東北大学 2025年度入試 後期 理系・文系 第2問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Common/SectorColoring/README.md)

扇形 P_1，…，P_n の塗り方は `c : Fin n → Color` で表す（`c i` は扇形 P_{i+1} の色）。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Common.SectorColoring

/-- 扇形を塗る色：黒，赤，青，黄，緑の 5 色。 -/
inductive Color
  | black
  | red
  | blue
  | yellow
  | green
  deriving DecidableEq

instance : Fintype Color :=
  ⟨{.black, .red, .blue, .yellow, .green}, by intro c; cases c <;> decide⟩

open Finset

/-- 扇形 P_{i+1} と P_{j+1} は隣り合う：P_k と P_{k+1}（1 ≤ k ≤ n - 1），または P_n と P_1。 -/
def Adj {n : ℕ} (i j : Fin n) : Prop :=
  (j : ℕ) = i + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0)

/-- 塗り分けの規則：P_1 を黒で塗り，隣り合う 2 つの扇形は互いに異なる色で塗る。 -/
def Rule {n : ℕ} (c : Fin n → Color) : Prop :=
  (∀ i : Fin n, (i : ℕ) = 0 → c i = .black) ∧ ∀ i j : Fin n, Adj i j → c i ≠ c j

instance {n : ℕ} : DecidablePred (Rule (n := n)) := fun c ↦ by
  unfold Rule Adj
  infer_instance

/-- 塗り分け方の総数 a_n。 -/
def a (n : ℕ) : ℕ := #{c : Fin n → Color | Rule c}

/-- (1) a_2 = 4，a_3 = 12，a_4 = 52，a_5 = 204。 -/
theorem part1 : a 2 = 4 ∧ a 3 = 12 ∧ a 4 = 52 ∧ a 5 = 204 := by
  sorry

/-- (2) n ≥ 2 のとき a_n = (4ⁿ + 4·(-1)ⁿ)/5。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = (4 ^ n + 4 * (-1) ^ n) / 5 := by
  sorry

end NyushiMath.Tohoku.Y2025.Common.SectorColoring
