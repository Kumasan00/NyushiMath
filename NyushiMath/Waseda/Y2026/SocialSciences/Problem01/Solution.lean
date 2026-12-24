module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 社会科学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SocialSciences/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SocialSciences.Problem01

/-- 不等式 |x + 2y| + |2x - y| ≦ 1 の表す領域 D。 -/
def D : Set (ℝ × ℝ) := {p | |p.1 + 2 * p.2| + |2 * p.1 - p.2| ≤ 1}

/-- (1) 領域 D は，4点 (1/5, 2/5)，(-2/5, 1/5)，(-1/5, -2/5)，(2/5, -1/5) をこの順に結んでできる
正方形の内部と周。 -/
theorem part1 :
    D = convexHull ℝ {(1 / 5, 2 / 5), (-2 / 5, 1 / 5), (-1 / 5, -2 / 5), (2 / 5, -1 / 5)} := by
  sorry

/-- (2) 領域 D における x - y の最大値は 3/5 で，そのとき (x, y) = (2/5, -1/5)。最小値は -3/5 で，
そのとき (x, y) = (-2/5, 1/5)。 -/
theorem part2 :
    IsGreatest ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' D) (3 / 5) ∧
      {p ∈ D | p.1 - p.2 = 3 / 5} = {(2 / 5, -1 / 5)} ∧
    IsLeast ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' D) (-3 / 5) ∧
      {p ∈ D | p.1 - p.2 = -3 / 5} = {(-2 / 5, 1 / 5)} := by
  sorry

/-- (3) 領域 D における |x| - |y| の最大値は 1/3 で，そのとき (x, y) = (±1/3, 0)。最小値は -1/3 で，
そのとき (x, y) = (0, ±1/3)。 -/
theorem part3 :
    IsGreatest ((fun p : ℝ × ℝ ↦ |p.1| - |p.2|) '' D) (1 / 3) ∧
      {p ∈ D | |p.1| - |p.2| = 1 / 3} = {(1 / 3, 0), (-1 / 3, 0)} ∧
    IsLeast ((fun p : ℝ × ℝ ↦ |p.1| - |p.2|) '' D) (-1 / 3) ∧
      {p ∈ D | |p.1| - |p.2| = -1 / 3} = {(0, 1 / 3), (0, -1 / 3)} := by
  sorry

end NyushiMath.Waseda.Y2026.SocialSciences.Problem01
