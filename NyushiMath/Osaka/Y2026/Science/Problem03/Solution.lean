module

public import Mathlib

/-!
# 大阪大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Science.Problem03

open Complex ComplexConjugate

/-- 実数 a と複素数 z に対して f(z) = {(1 - ai)z + (1 + ai) z̄}/2。 -/
noncomputable def f (a : ℝ) (z : ℂ) : ℂ := ((1 - a * I) * z + (1 + a * I) * conj z) / 2

/-- (1) f(z) は実数である。 -/
theorem part1 (a : ℝ) (z : ℂ) : (f a z).im = 0 := by
  sorry

/-- (2) の対象：|z| = 1 かつ f(z){f(z) - f(i) - 2} = -2f(i) となる複素数 z の個数 N(a)。 -/
noncomputable def N (a : ℝ) : ℕ∞ :=
  {z : ℂ | ‖z‖ = 1 ∧ f a z * (f a z - f a I - 2) = -2 * f a I}.encard

/-- (2) N(a) は，|a| < √3 または a = 2 のとき 2，a = ±√3 のとき 3，
|a| > √3 かつ a ≠ 2 のとき 4。 -/
theorem part2 (a : ℝ) :
    N a = if |a| < √3 ∨ a = 2 then 2 else if |a| = √3 then 3 else 4 := by
  sorry

end NyushiMath.Osaka.Y2026.Science.Problem03
