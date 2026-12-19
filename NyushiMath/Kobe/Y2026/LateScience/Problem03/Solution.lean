module

public import Mathlib

/-!
# 神戸大学 2026年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem03

open Real Filter Topology

/-- (1) x > 0 のとき，(4^x)^{log₂(7^{1/x})} = 49。 -/
theorem part1 (x : ℝ) (hx : 0 < x) :
    ((4 : ℝ) ^ x) ^ logb 2 ((7 : ℝ) ^ (1 / x)) = 49 := by
  sorry

/-- 関数 f(x) = x^{log(2^{log x})}（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := x ^ log ((2 : ℝ) ^ log x)

/-- (2) x → +0 で f(x) → ∞，x → ∞ で f(x) → ∞。
f は 0 < x ≤ 1 で減少，x ≥ 1 で増加し，x = 1 で最小値 1 をとる。 -/
theorem part2 :
    Tendsto f (𝓝[>] 0) atTop ∧ Tendsto f atTop atTop ∧
      StrictAntiOn f (Set.Ioc 0 1) ∧ StrictMonoOn f (Set.Ici 1) ∧
      IsLeast (f '' Set.Ioi 0) 1 ∧ f 1 = 1 := by
  sorry

end NyushiMath.Kobe.Y2026.LateScience.Problem03
