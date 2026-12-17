module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem03/README.md)

さいころを n 回投げた結果を `ω : Fin n → Fin 6` で表す（`ω k` は k + 1 回目の結果）。6ⁿ 通りの
列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem03

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 事象 E の確率：さいころを n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ n

/-- X_{k+1}：k + 1 回目に出た目を 4 で割った余り（添字 `k : Fin n` は 0 始まり）。 -/
def X {n : ℕ} (ω : Fin n → Fin 6) (k : Fin n) : ℕ := face (ω k) % 4

/-- (1) n = 2 のとき，積 X₁X₂ が 6 以下である確率は 35/36。 -/
theorem part1 : prob 2 (fun ω ↦ X ω 0 * X ω 1 ≤ 6) = 35 / 36 := by
  sorry

/-- (2) 積 X₁X₂⋯Xₙ が 4 の倍数（0 を含む）である確率は 1 - (2n + 3)/(3·2ⁿ)。 -/
theorem part2 (n : ℕ) :
    prob n (fun ω ↦ 4 ∣ ∏ k, X ω k) = 1 - (2 * n + 3) / (3 * 2 ^ n) := by
  sorry

/-- (3) 積 X₁X₂⋯Xₙ を 3 で割った余りが 2 である確率は 2ⁿ⁻¹/3ⁿ。 -/
theorem part3 (n : ℕ) (hn : 1 ≤ n) :
    prob n (fun ω ↦ (∏ k, X ω k) % 3 = 2) = 2 ^ (n - 1) / 3 ^ n := by
  sorry

end NyushiMath.Chiba.Y2026.LateScience.Problem03
