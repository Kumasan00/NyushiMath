module

public import Mathlib

/-!
# 滋賀医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2026/Medicine/Problem02/README.md)

数 c が書かれたカードを `c : Fin 10` で表す。3 回の操作で取り出したカードの列を
`ω : Fin 3 → Fin 10` で表す（`ω k` は k + 1 回目に出た数 a_{k+1}）。
取り出したカードはもとに戻すので，10³ 通りの列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2026.Medicine.Problem02

open Finset

/-- 事象 E の確率：3 回の操作で取り出したカードの 10³ 通りの列 ω（どれも同様に確からしい）の
うち E を満たすものの割合。 -/
def prob (E : (Fin 3 → Fin 10) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 10 ^ 3

/-- (1) a₁，a₂，a₃ の中に素数が含まれる確率は 98/125。 -/
theorem part1 : prob (fun ω ↦ ∃ k, (ω k : ℕ).Prime) = 98 / 125 := by
  sorry

/-- (2) a₁ < a₂ < a₃ であり，a₂ が a₁ の倍数，かつ a₃ が a₂ の倍数である確率は 7/1000。 -/
theorem part2 :
    prob (fun ω ↦ ((ω 0 : ℕ) < (ω 1 : ℕ) ∧ (ω 1 : ℕ) < (ω 2 : ℕ)) ∧
      (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) = 7 / 1000 := by
  sorry

/-- (3) a₂ が a₁ の倍数であり，かつ a₃ が a₂ の倍数である確率は 77/1000。 -/
theorem part3 :
    prob (fun ω ↦ (ω 0 : ℕ) ∣ (ω 1 : ℕ) ∧ (ω 1 : ℕ) ∣ (ω 2 : ℕ)) = 77 / 1000 := by
  sorry

end NyushiMath.ShigaMed.Y2026.Medicine.Problem02
