module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateScience.Problem03

open Complex Real

/-- 図形 C：√2|z| = |z + √2 i| をみたす複素数 z 全体。 -/
noncomputable def C : Set ℂ := {z | √2 * ‖z‖ = ‖z + √2 * I‖}

/-- C 上にある複素数 z に対して w = z + 2/z。 -/
noncomputable def w (z : ℂ) : ℂ := z + 2 / z

/-- (1) C は中心 √2 i，半径 2 の円である。 -/
theorem part1 : C = Metric.sphere (√2 * I) 2 := by
  sorry

/-- (2) C 上の z について |w| = 2√2。 -/
theorem part2 : ∀ z ∈ C, ‖w z‖ = 2 * √2 := by
  sorry

/-- (3) z が C 上を動くとき，w の虚部がとりうる値の範囲は 0 以上 2√2 以下。 -/
theorem part3 : (fun z ↦ (w z).im) '' C = Set.Icc 0 (2 * √2) := by
  sorry

end NyushiMath.YNU.Y2025.LateScience.Problem03
