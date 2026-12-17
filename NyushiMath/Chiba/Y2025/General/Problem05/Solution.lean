module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem05

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 出た目 d に応じて点 P を動かす量：1 または 2 なら x 軸方向に +1，3 または 4 なら y 軸方向に
+1，5 または 6 なら y 軸方向に -1。 -/
def step (d : Fin 6) : ℤ × ℤ :=
  if face d = 1 ∨ face d = 2 then (1, 0)
  else if face d = 3 ∨ face d = 4 then (0, 1)
  else (0, -1)

/-- 出た目の列が ω のとき，k 回目の試行直後の点 P の座標 (x_k, y_k)：原点から，最初の k 回に
動かした量の和。 -/
def pos {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) : ℤ × ℤ :=
  ∑ i : Fin n with i.val < k, step (ω i)

/-- 事象 E の確率：試行を n 回行った結果の 6ⁿ 通りの目の列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- (1) x₆ = y₆ = 0 となる確率は 20/729。 -/
theorem part1 : prob 6 (fun ω ↦ (pos ω 6).1 = 0 ∧ (pos ω 6).2 = 0) = 20 / 729 := by
  sorry

/-- (2) y₆ = 0 となる確率は 47/243。 -/
theorem part2 : prob 6 (fun ω ↦ (pos ω 6).2 = 0) = 47 / 243 := by
  sorry

/-- (3) y₁, …, y₅ がすべて 0 以上で，かつ y₆ = 0 となる確率は 17/243。 -/
theorem part3 :
    prob 6 (fun ω ↦ (∀ k ∈ Icc (1 : ℕ) 5, 0 ≤ (pos ω k).2) ∧ (pos ω 6).2 = 0) = 17 / 243 := by
  sorry


end NyushiMath.Chiba.Y2025.General.Problem05
