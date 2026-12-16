module

public import Mathlib

/-!
# 北海道大学 2025年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem03

open Filter Topology Real

/-- 定積分 I(a, n) = ∫₀^{2π} e^{ax} sin(nx) dx（a は実数，n は自然数）。 -/
noncomputable def I (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0)..(2 * π), Real.exp (a * x) * Real.sin (n * x)

/-- (1) I(a, n) = n(1 - e^{2πa})/(a² + n²)。 -/
theorem part1 (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    I a n = n * (1 - Real.exp (2 * π * a)) / (a ^ 2 + n ^ 2) := by
  sorry

/-- (2) aₙ = log n/(2π) のとき，lim_{n→∞} I(aₙ, n) = -1。 -/
theorem part2 : Tendsto (fun n : ℕ ↦ I (Real.log n / (2 * π)) n) atTop (𝓝 (-1)) := by
  sorry

end NyushiMath.Hokkaido.Y2025.Science.Problem03
