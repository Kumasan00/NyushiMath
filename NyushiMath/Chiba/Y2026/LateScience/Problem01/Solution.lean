module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem01

open Complex

/-- (1) w = 2 + i のとき，|z + wi|² = |z|² + |w|² を満たす点 z 全体は，z = x + iy として
直線 y = x/2 である。 -/
theorem part1 :
    {z : ℂ | ‖z + (2 + I) * I‖ ^ 2 = ‖z‖ ^ 2 + ‖2 + I‖ ^ 2} = {z | z.im = z.re / 2} := by
  sorry

/-- (2) w = 3 のとき，|z + wi| = 2|z| を満たす点 z 全体は，中心 i，半径 2 の円周である。 -/
theorem part2 : {z : ℂ | ‖z + 3 * I‖ = 2 * ‖z‖} = {z | ‖z - I‖ = 2} := by
  sorry

/-- (3) |z| ≠ |w| ならば z + wi ≠ 0。 -/
theorem part3 (z w : ℂ) (h : ‖z‖ ≠ ‖w‖) : z + w * I ≠ 0 := by
  sorry

end NyushiMath.Chiba.Y2026.LateScience.Problem01
