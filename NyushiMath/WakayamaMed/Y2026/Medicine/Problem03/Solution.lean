module

public import Mathlib

/-!
# 和歌山県立医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2026.Medicine.Problem03

/-- 二次関数 f(x) = ax(1 - x)。 -/
def f (a x : ℝ) : ℝ := a * x * (1 - x)

/-- (1) 0 ≤ x ≤ 1 のとき，0 ≤ f(x) ≤ 1 である。 -/
theorem part1 {a : ℝ} (ha : a ∈ Set.Ioc 1 4) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    f a x ∈ Set.Icc 0 1 := by
  sorry

/-- (2) 方程式 f(x) = x の実数解は x = 0，1 - 1/a である。 -/
theorem part2 {a : ℝ} (ha : a ∈ Set.Ioc 1 4) : {x | f a x = x} = {0, 1 - 1 / a} := by
  sorry

/-- (3) 方程式 f(f(x)) = x が異なる4つの実数解をもつのは，3 < a ≤ 4 のときである。 -/
theorem part3 {a : ℝ} (ha : a ∈ Set.Ioc 1 4) :
    {x | f a (f a x) = x}.encard = 4 ↔ a ∈ Set.Ioc 3 4 := by
  sorry

end NyushiMath.WakayamaMed.Y2026.Medicine.Problem03
