module

public import Mathlib
public import NyushiMath.Kyushu.Y2025.Common.SquareRemainders.Solution

/-!
# 九州大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Humanities/Problem03/README.md)

理系 第3問と共通。設定と証明は `NyushiMath.Kyushu.Y2025.Common.SquareRemainders` にある。
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Humanities.Problem03

open NyushiMath.Kyushu.Y2025.Common.SquareRemainders

/-- (1) 整数 n について，n² を 8 で割った余りは 0，1，4 のいずれかである。 -/
theorem part1 (n : ℤ) : n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 :=
  Common.SquareRemainders.part1 n

/-- (2) 2^m = n² + 3 をみたす 0 以上の整数の組 (m, n) は (2, 1) のみ。 -/
theorem part2 : {(m, n) : ℕ × ℕ | IsSolution m n} = {(2, 1)} :=
  Common.SquareRemainders.part2

end NyushiMath.Kyushu.Y2025.Humanities.Problem03
