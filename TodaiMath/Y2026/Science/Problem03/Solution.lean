module

public import Mathlib

/-!
# 2026年度入試 理科 第3問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Science/Problem03/README.md)

xy 平面上の点 (x, y, 0) を `ℝ × ℝ` の (x, y) と同一視して図示する。
-/

@[expose] public section

namespace TodaiMath.Y2026.Science.Problem03

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- xy 平面上の点 (x, y, 0)。 -/
def onXY (X : ℝ × ℝ) : Space := !₂[X.1, X.2, 0]

/-- P, Q, R は球面 S（原点中心，半径 5）上の相異なる3点で，P, Q は xy 平面上にあり，
三角形 PQR の重心は G(2, 0, 1)。 -/
def Cond (P Q R : Space) : Prop :=
  ‖P‖ = 5 ∧ ‖Q‖ = 5 ∧ ‖R‖ = 5 ∧ P ≠ Q ∧ Q ≠ R ∧ R ≠ P ∧ P 2 = 0 ∧ Q 2 = 0 ∧
    (1 / 3 : ℝ) • (P + Q + R) = !₂[2, 0, 1]

/-- (1) 中点 M の軌跡は円 (x - 3)² + y² = 4 から点 (5, 0) を除いたもの。 -/
theorem part1 :
    {X : ℝ × ℝ | ∃ P Q R, Cond P Q R ∧ midpoint ℝ P Q = onXY X} =
      {X | (X.1 - 3) ^ 2 + X.2 ^ 2 = 4} \ {(5, 0)} := by
  sorry

/-- (2) 線分 PQ の通過範囲は，円板 x² + y² ≤ 25 と双曲線 (x - 3)²/4 - y²/5 = 1 の
2つの枝の間（境界を含む）の共通部分から，点 (5, 0) を除いたもの。 -/
theorem part2 :
    {X : ℝ × ℝ | ∃ P Q R, Cond P Q R ∧ onXY X ∈ segment ℝ P Q} =
      {X | X.1 ^ 2 + X.2 ^ 2 ≤ 25 ∧ 5 * (X.1 - 3) ^ 2 - 4 * X.2 ^ 2 ≤ 20} \ {(5, 0)} := by
  sorry

end TodaiMath.Y2026.Science.Problem03
