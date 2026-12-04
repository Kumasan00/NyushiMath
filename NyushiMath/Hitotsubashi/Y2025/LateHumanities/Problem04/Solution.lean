module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem04/README.md)

硬貨を 7 回投げた結果を `s : Fin 7 → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2⁷ 通りの結果はどれも同様に確からしい。
試行が 7 回より前に終了するときも 7 回目まで硬貨を投げると考え，終了後に投げた結果は
試行に影響しないとする。
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem04

/-- 1 回の操作で P を動かす量：表が出れば +1，裏が出れば -1。 -/
def move (b : Bool) : ℤ := if b then 1 else -1

/-- 原点 0 から始めて，P を k 回移動させた後の P の位置：1 回目から k 回目までの移動量の和。 -/
def pos (s : Fin 7 → Bool) (k : ℕ) : ℤ := ∑ i : Fin 7 with i.val < k, move (s i)

/-- P を移動させた回数：P が 3 または -2 に移動したとき，もしくは移動させた回数が 7 回に
なったときに終了するので，pos s k = 3 または pos s k = -2 または k = 7 となる最小の k
（k = 0 では P は原点にあるので終了しない）。 -/
def moves (s : Fin 7 → Bool) : ℕ :=
  Nat.find (p := fun k ↦ (pos s k = 3 ∨ pos s k = -2) ∨ k = 7) ⟨7, Or.inr rfl⟩

/-- 事象 E の確率：2⁷ 通りの硬貨の出方のうち E が起こるものの割合。 -/
def prob (E : (Fin 7 → Bool) → Prop) [DecidablePred E] : ℚ :=
  ((Finset.univ.filter E).card : ℚ) / 2 ^ 7

/-- (1) P をちょうど 4 回移動させる確率は 1/8 である。 -/
theorem part1 : prob (fun s ↦ moves s = 4) = 1 / 8 := by
  sorry

/-- (2) 試行を終了したときに P が 3 にある確率は 9/32 である。 -/
theorem part2 : prob (fun s ↦ pos s (moves s) = 3) = 9 / 32 := by
  sorry

/-- (3) P を 7 回移動させる確率は 21/64 である。 -/
theorem part3 : prob (fun s ↦ moves s = 7) = 21 / 64 := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem04
