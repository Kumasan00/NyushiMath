module

public import Mathlib
public import NyushiMath.Kyushu.Y2025.Common.DicePolynomial.Solution

/-!
# 九州大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Humanities/Problem04/README.md)

理系 第5問と共通。設定と証明は `NyushiMath.Kyushu.Y2025.Common.DicePolynomial` にある。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Humanities.Problem04

open NyushiMath.Kyushu.Y2025.Common.DicePolynomial

/-- (1) f(x) = 0 をみたす実数 x の個数が 1 個である確率は 13/27。 -/
theorem part1 : prob (fun (a, b, c) ↦ {x : ℝ | f a b c x = 0}.ncard = 1) = 13 / 27 :=
  Common.DicePolynomial.part1

/-- (2) f(x) = 0 をみたす自然数 x の個数が 3 個である確率は 5/54。 -/
theorem part2 : prob (fun (a, b, c) ↦ {n : ℕ | 1 ≤ n ∧ f a b c n = 0}.ncard = 3) = 5 / 54 :=
  Common.DicePolynomial.part2

end NyushiMath.Kyushu.Y2025.Humanities.Problem04
