module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem05

open Filter Topology

/-- 不等式 lim_{n→∞} ∫₀¹⁰⁰ x^k e^{-x} sin²(nx) dx > 10：極限が存在して，その値が 10 より大きい。 -/
def IneqHolds (k : ℕ) : Prop :=
  ∃ L, Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..100, x ^ k * Real.exp (-x) * Real.sin (n * x) ^ 2)
    atTop (𝓝 L) ∧ 10 < L

/-- 不等式をみたす最小の正の整数 k は 4 である。 -/
theorem main : IsLeast {k : ℕ | 0 < k ∧ IneqHolds k} 4 := by
  sorry

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem05
