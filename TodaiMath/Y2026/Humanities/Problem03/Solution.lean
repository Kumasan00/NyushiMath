module

public import Mathlib

/-!
# 2026年度入試 文科 第3問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2026.Humanities.Problem03

/-- f(x) = (a/8)(x - 1)² + 2/a - 3。 -/
noncomputable def f (a x : ℝ) : ℝ := a / 8 * (x - 1) ^ 2 + 2 / a - 3

/-- 整数 n に対し，2n ≤ x < 2n + 1 で g(x) = x - 2n，2n + 1 ≤ x < 2n + 2 で g(x) = -x + 2n + 2。
x を含む区間の n は ⌊x/2⌋。 -/
noncomputable def g (x : ℝ) : ℝ :=
  let n := ⌊x / 2⌋
  if x < 2 * n + 1 then x - 2 * n else -x + 2 * n + 2

/-- (1) x ≥ 4 において f(x) > g(x)。 -/
theorem part1 (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < 1) (x : ℝ) (hx : 4 ≤ x) : g x < f a x := by
  sorry

/-- (2) x ≥ 0 における共有点の個数は，a < 4 - 2√3 で 2，a = 4 - 2√3 で 3，a > 4 - 2√3 で 4。 -/
theorem part2 (a : ℝ) (ha₀ : 1 / 2 < a) (ha₁ : a < 2 / 3) :
    {x | 0 ≤ x ∧ f a x = g x}.ncard =
      if a < 4 - 2 * √3 then 2 else if a = 4 - 2 * √3 then 3 else 4 := by
  sorry

end TodaiMath.Y2026.Humanities.Problem03
