module

public import Mathlib

/-!
# 大阪大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Humanities.Problem03

open Set

/-- 関数 f(x) = 4ax³ + (1 - a)/a - 6∫_{x-1}^{x} (t² + t) dt。 -/
noncomputable def f (a x : ℝ) : ℝ :=
  4 * a * x ^ 3 + (1 - a) / a - 6 * ∫ t in (x - 1)..x, (t ^ 2 + t)

/-- f(x) の 0 ≤ x ≤ 1 における最小値が正となるような a の範囲は
0 < a < (3 - √5)/4 または 2 < a。 -/
theorem main (a : ℝ) (ha : 0 < a) :
    (∃ m, IsLeast (f a '' Icc 0 1) m ∧ 0 < m) ↔ a ∈ Ioo 0 ((3 - √5) / 4) ∪ Ioi 2 := by
  sorry

end NyushiMath.Osaka.Y2026.Humanities.Problem03
