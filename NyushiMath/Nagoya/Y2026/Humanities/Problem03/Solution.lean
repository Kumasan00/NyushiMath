module

public import Mathlib
public import NyushiMath.Nagoya.Y2026.Common.StripRandomWalk.Solution

/-!
# 名古屋大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Humanities/Problem03/README.md)

理系 第4問と共通。設定と証明は `NyushiMath.Nagoya.Y2026.Common.StripRandomWalk` にある。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Humanities.Problem03

open NyushiMath.Nagoya.Y2026.Common.StripRandomWalk

/-- (1) P₁ = 1，P₂ = 7/9，P₃ = 17/27。 -/
theorem part1 : P 1 = 1 ∧ P 2 = 7 / 9 ∧ P 3 = 17 / 27 :=
  Common.StripRandomWalk.part1

/-- (2) a_{n+1} = (a_n + b_n)/3，b_{n+1} = (2a_n + b_n)/3。 -/
theorem part2 : ∀ n ≥ 1, a (n + 1) = (a n + b n) / 3 ∧ b (n + 1) = (2 * a n + b n) / 3 :=
  Common.StripRandomWalk.part2

/-- (3) P_{n+2} = (2/3)P_{n+1} + (1/9)P_n。 -/
theorem part3 : ∀ n ≥ 1, P (n + 2) = 2 / 3 * P (n + 1) + 1 / 9 * P n :=
  Common.StripRandomWalk.part3

/-- (4) α = (1 + √2)/3 とおくと，1 以上のすべての整数 n に対して P_n ≤ α^(n-1)。 -/
theorem part4 : ∀ n ≥ 1, (P n : ℝ) ≤ ((1 + √2) / 3) ^ (n - 1) :=
  Common.StripRandomWalk.part4

end NyushiMath.Nagoya.Y2026.Humanities.Problem03
