module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 後期 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/LateMedicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.LateMedicine.Problem02

open Filter Topology Real

/-- 関数 f(x) = x(log|x|)²（x ≠ 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := x * log |x| ^ 2

/-- (1) 0 < x ≤ 1 のとき |log x| < 3/∛x。 -/
theorem part1 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : |log x| < 3 / x ^ (1 / 3 : ℝ) := by
  sorry

/-- (2) x → 0 のとき f(x) の極限値は 0。 -/
theorem part2 : Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  sorry

/-- (3) t → -∞ のとき ∫ₜ⁻² dx/f(x) の極限値は -1/log 2。 -/
theorem part3 : Tendsto (fun t ↦ ∫ x in t..(-2), 1 / f x) atBot (𝓝 (-(1 / log 2))) := by
  sorry

end NyushiMath.OMPU.Y2026.LateMedicine.Problem02
