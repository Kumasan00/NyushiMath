module

public import Mathlib

/-!
# 東京慈恵会医科大学 2025年度入試 医学科 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2025/Medicine/Problem01/README.md)

さいころを 3 回投げた結果を `ω : Fin 3 → Fin 6` で表す（`ω 0`，`ω 1`，`ω 2` が順に 1，2，3 回目の結果で，
出た目は `ω i + 1`）。問題文の X₁，X₂，X₃ は `X ω 0`，`X ω 1`，`X ω 2` である。
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2025.Medicine.Problem01

open Finset

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- i + 1 回目に出る目 X_{i+1}（i = 0，1，2）。 -/
def X (ω : Fin 3 → Fin 6) (i : Fin 3) : ℕ := face (ω i)

/-- 事象 E の確率：さいころを 3 回投げた結果の 6³ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 6) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 6 ^ 3

/-- (ア) 積 X₁X₂X₃ が 10 の倍数になる確率は 1/3。(イ) 和 X₁ + X₂，X₂ + X₃，X₃ + X₁ がいずれも
6 の倍数にならない確率は 31/54。 -/
theorem main :
    prob (fun ω ↦ 10 ∣ X ω 0 * X ω 1 * X ω 2) = 1 / 3 ∧
      prob (fun ω ↦ ¬ 6 ∣ X ω 0 + X ω 1 ∧ ¬ 6 ∣ X ω 1 + X ω 2 ∧ ¬ 6 ∣ X ω 2 + X ω 0) =
        31 / 54 := by
  sorry

end NyushiMath.Jikei.Y2025.Medicine.Problem01
