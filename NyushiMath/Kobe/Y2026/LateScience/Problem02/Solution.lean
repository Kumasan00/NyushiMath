module

public import Mathlib

/-!
# 神戸大学 2026年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem02

open Real

/-- 関数 f(x) = tan x - x²/2（定義域は -π/2 < x < π/2）。 -/
noncomputable def f (x : ℝ) : ℝ := tan x - x ^ 2 / 2

/-- 0 ≤ x ≤ 1 における y = f(x) の逆関数 x = g(y)：g は f による [0, 1] の像を [0, 1] に写し，
そこで f と互いに逆。 -/
def IsInverse (g : ℝ → ℝ) : Prop :=
  Set.MapsTo g (f '' Set.Icc 0 1) (Set.Icc 0 1) ∧ Set.InvOn g f (Set.Icc 0 1) (f '' Set.Icc 0 1)

/-- (1) 0 ≤ x ≤ 1 において f'(x) > 0。 -/
theorem part1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < deriv f x := by
  sorry

/-- 0 ≤ x ≤ 1 における y = f(x) の逆関数 g が存在する。 -/
theorem exists_isInverse : ∃ g, IsInverse g := by
  sorry

/-- (2) a = f(π/4) で，g'(a) = 4/(8 - π)，g''(a) = -192/(8 - π)³。 -/
theorem part2 (g : ℝ → ℝ) (hg : IsInverse g) :
    HasDerivAt g (4 / (8 - π)) (f (π / 4)) ∧
      HasDerivAt (deriv g) (-192 / (8 - π) ^ 3) (f (π / 4)) := by
  sorry

/-- (3) ∫_{f(0)}^{f(1)} g(y) dy = tan 1 + log(cos 1) - 1/3。 -/
theorem part3 (g : ℝ → ℝ) (hg : IsInverse g) :
    ∫ y in f 0..f 1, g y = tan 1 + log (cos 1) - 1 / 3 := by
  sorry

end NyushiMath.Kobe.Y2026.LateScience.Problem02
