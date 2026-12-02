module

public import Mathlib

/-!
# 京都大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2025/Science/Problem05/README.md)

xy 平面上の点 (x, y, 0) を (x, y) と同一視して図示する。
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2025.Science.Problem05

open Real

/-- 点 A(0, 0, √2/4)。 -/
noncomputable def A : ℝ × ℝ × ℝ := (0, 0, √2 / 4)

/-- 点 P(cos θ, sin θ, (1/2) cos θ)。 -/
noncomputable def P (θ : ℝ) : ℝ × ℝ × ℝ := (cos θ, sin θ, cos θ / 2)

/-- Q は直線 AP と xy 平面の交点：Q は直線 AP 上にあり，かつ xy 平面上（z 座標が 0）にある。 -/
def IsQ (θ : ℝ) (Q : ℝ × ℝ × ℝ) : Prop := Q ∈ line[ℝ, A, P θ] ∧ Q.2.2 = 0

/-- θ が -π/4 < θ < π/4 を動くときの Q の軌跡は，双曲線 (x + √2)² - y² = 1 の
x < -√2 の部分（左側の枝全体）である。 -/
theorem main :
    {X : ℝ × ℝ | ∃ θ, -(π / 4) < θ ∧ θ < π / 4 ∧ IsQ θ (X.1, X.2, 0)} =
      {X | (X.1 + √2) ^ 2 - X.2 ^ 2 = 1 ∧ X.1 < -√2} := by
  sorry

end NyushiMath.Kyoto.Y2025.Science.Problem05
