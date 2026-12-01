module

public import Mathlib

/-!
# 京都大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Science.Problem05

open MeasureTheory Set Real

/-- 領域 D_a：-π/2 ≤ x ≤ π/2 で，2曲線 y = sin(x + a)，y = sin(x - a) の間にある点全体。 -/
def D (a : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-(π / 2)) (π / 2) ∧ p.2 ∈ uIcc (sin (p.1 + a)) (sin (p.1 - a))}

/-- D_a を x 軸のまわりに1回転してできる立体：D_a の点 (x, y) を x 軸のまわりに角 θ だけ
回転した点 (x, y cos θ, y sin θ) 全体。 -/
def solid (a : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D a, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- 立体の体積は，0 < a ≤ π/2 のとき πa + (3π/2) sin 2a，π/2 < a < π のとき
π(π - a) - (3π/2) sin 2a。 -/
theorem main (a : ℝ) (ha₀ : 0 < a) (ha₁ : a < π) :
    (volume (solid a)).toReal =
      if a ≤ π / 2 then π * a + 3 * π / 2 * sin (2 * a)
      else π * (π - a) - 3 * π / 2 * sin (2 * a) := by
  sorry

end NyushiMath.Kyoto.Y2026.Science.Problem05
