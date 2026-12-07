module

public import Mathlib
public import NyushiMath.Tohoku.Y2026.Common.WeightedPythagorean.Solution

/-!
# 東北大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Humanities/Problem02/README.md)

理系 第2問と共通。設定と証明は `NyushiMath.Tohoku.Y2026.Common.WeightedPythagorean` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Humanities.Problem02

open NyushiMath.Tohoku.Y2026.Common.WeightedPythagorean

/-- (1) (a, b, c) = (1, 2, 3) は a² + 2b² = c² を満たす正の整数の組である。 -/
theorem part1 : IsSolution 1 2 3 :=
  Common.WeightedPythagorean.part1

/-- (2) a² + 2b² = c² を満たす正の整数の組 (a, b, c) は無数に存在する。 -/
theorem part2 : {(a, b, c) : ℕ × ℕ × ℕ | IsSolution a b c}.Infinite :=
  Common.WeightedPythagorean.part2

/-- (3) a² + 2b² = c² を満たす正の整数の組では a + c と b は偶数であり，さらに a と c が偶数
ならば b は 4 の倍数である。 -/
theorem part3 (a b c : ℕ) (h : IsSolution a b c) :
    (Even (a + c) ∧ Even b) ∧ (Even a ∧ Even c → 4 ∣ b) :=
  Common.WeightedPythagorean.part3 a b c h

end NyushiMath.Tohoku.Y2026.Humanities.Problem02
