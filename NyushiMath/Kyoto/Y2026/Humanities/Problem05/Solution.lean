module

public import Mathlib
public import NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation.Solution

/-!
# 京都大学 2026年度入試 文系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem05/README.md)

理系 第6問と共通。設定と証明は `NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation` にある。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem05

open NyushiMath.Kyoto.Y2026.Common.MaxCardExpectation

/-- X の期待値は 3(n + 1)/4 である。 -/
theorem main (n : ℕ) (hn : 3 ≤ n) : expectation n = 3 * ((n : ℚ) + 1) / 4 :=
  Common.MaxCardExpectation.main n hn

end NyushiMath.Kyoto.Y2026.Humanities.Problem05
