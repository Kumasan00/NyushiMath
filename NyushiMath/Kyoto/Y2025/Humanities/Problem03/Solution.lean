module

public import Mathlib

/-!
# 京都大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Humanities/Problem03/README.md)

硬貨を n 回投げた結果を `s : Fin n → Bool` で表す。`s i` は i + 1 回目の結果で，
表を `true`，裏を `false` とする。2ⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Humanities.Problem03

/-- 1 回の試行で記録する数字：表が出たら 1，裏が出たら 2。 -/
def record (b : Bool) : ℕ := if b then 1 else 2

/-- 記録された順に数字を左から並べた n 桁の十進数 X。`Nat.ofDigits` はリストの先頭を
一の位とするので，記録の列を逆順にして渡す（1 回目 1，2 回目 2 なら X = 12）。 -/
def X {n : ℕ} (s : Fin n → Bool) : ℕ := Nat.ofDigits 10 (List.ofFn fun i ↦ record (s i)).reverse

/-- X が 6 で割り切れる確率：2ⁿ 通りの硬貨の出方のうち 6 ∣ X となるものの割合。 -/
def p (n : ℕ) : ℚ := ((Finset.univ.filter fun s : Fin n → Bool ↦ 6 ∣ X s).card : ℚ) / 2 ^ n

/-- X が 6 で割り切れる確率は 1/6 + (-1)ⁿ/(3·2ⁿ) である。 -/
theorem main (n : ℕ) (hn : 0 < n) : p n = 1 / 6 + (-1) ^ n / (3 * 2 ^ n) := by
  sorry

end NyushiMath.Kyoto.Y2025.Humanities.Problem03
