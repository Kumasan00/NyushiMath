module

public import Mathlib

/-!
# 東北大学 2025年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateHumanities.Problem04

open MeasureTheory RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 C: y = x² + 2。 -/
def C : Set Plane := {X | X 1 = X 0 ^ 2 + 2}

/-- 直線 l: y = (1/2)x - 1。 -/
def l : Set Plane := {X | X 1 = 1 / 2 * X 0 - 1}

/-- 直線 m：点 P を通り l に垂直な直線（P は l 上の点なので，l と P で垂直に交わる）。
ベクトル X - P が l 上の任意の2点 A, B を結ぶベクトル B - A と直交する点 X 全体。 -/
def m (P : Plane) : Set Plane := {X | ∀ A ∈ l, ∀ B ∈ l, ⟪X - P, B - A⟫ = 0}

/-- 点 Q の定め方：m と C の共有点が2つある場合は直線 l に近い方，1つのみの場合はその共有点。 -/
def IsQ (P Q : Plane) : Prop :=
  (∃ R, R ≠ Q ∧ m P ∩ C = ({Q, R} : Set Plane) ∧ Metric.infDist Q l < Metric.infDist R l) ∨
    m P ∩ C = {Q}

/-- (2) の対象：P が l 上を x 座標 4/5 ≤ x ≤ 12/5 の範囲（(1) の値を代入）で動くとき，
線分 PQ が通過してできる図形。 -/
def swept : Set Plane :=
  {X | ∃ P ∈ l, P 0 ∈ Set.Icc (4 / 5) (12 / 5) ∧ ∃ Q, IsQ P Q ∧ X ∈ segment ℝ P Q}

/-- (1) P が l 上の x 座標 12/5 以下の点で，m と C が共有点をもつような P の x 座標 a の
とり得る値の範囲は 4/5 ≤ a ≤ 12/5。 -/
theorem part1 (a : ℝ) :
    (∃ P ∈ l, P 0 ≤ 12 / 5 ∧ (m P ∩ C).Nonempty ∧ P 0 = a) ↔ a ∈ Set.Icc (4 / 5) (12 / 5) := by
  sorry

/-- (2) 線分 PQ が通過してできる図形の面積は 76/15。 -/
theorem part2 : (volume swept).toReal = 76 / 15 := by
  sorry

end NyushiMath.Tohoku.Y2025.LateHumanities.Problem04
