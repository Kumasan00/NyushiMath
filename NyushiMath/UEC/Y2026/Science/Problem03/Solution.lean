module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.Science.Problem03

open EuclideanGeometry Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 円 C₁：(x + 2)² + y² = 1。 -/
def C₁ : Set Plane := {X | (X 0 + 2) ^ 2 + X 1 ^ 2 = 1}

/-- 円 C₂：(x - 2)² + y² = 1。 -/
def C₂ : Set Plane := {X | (X 0 - 2) ^ 2 + X 1 ^ 2 = 1}

/-- 円 C₁ 上の点 Pα(-2 + cos α, sin α)。 -/
noncomputable def Pα (α : ℝ) : Plane := !₂[-2 + cos α, sin α]

/-- L(α)：点 Q が円 C₂ 上を動くときの線分 PαQ の長さの最小値が l。 -/
def IsL (α l : ℝ) : Prop := IsLeast ((fun Q ↦ dist (Pα α) Q) '' C₂) l

/-- 直線 ℓ の傾きが m：ℓ はある実数 c について直線 y = mx + c。 -/
def HasSlope (ℓ : AffineSubspace ℝ Plane) (m : ℝ) : Prop :=
  ∃ c, (ℓ : Set Plane) = {X | X 1 = m * X 0 + c}

/-- 四角形 PQRS が正方形：4辺の長さが等しく（P ≠ Q），4つの角がすべて直角。 -/
def IsSquareQuad (P Q R S : Plane) : Prop :=
  P ≠ Q ∧ dist P Q = dist Q R ∧ dist Q R = dist R S ∧ dist R S = dist S P ∧
    ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 ∧ ∠ Q R S = π / 2 ∧ ∠ R S P = π / 2

/-- (3)(4) の設定：P は C₁ 上，Q は C₂ 上の点で，四角形 PQRS は正方形，R の y 座標は正。 -/
def Setting (P Q R S : Plane) : Prop :=
  P ∈ C₁ ∧ Q ∈ C₂ ∧ IsSquareQuad P Q R S ∧ 0 < R 1

/-- (4) の対象：点 S の y 座標のとりうる値全体。 -/
def yValues : Set ℝ := {y | ∃ P Q R S, Setting P Q R S ∧ S 1 = y}

/-- (4) の対象：P，Q のとき，ある R，S で設定をみたし，S の y 座標が最大となる。 -/
def IsMaximizer (P Q : Plane) : Prop := ∃ R S, Setting P Q R S ∧ IsGreatest yValues (S 1)

/-- (1) L(α) = √(17 - 8cos α) - 1 で，L(α) の 0 ≤ α < 2π での最大値は 4。 -/
theorem part1 :
    (∀ α ∈ Set.Ico 0 (2 * π), IsL α (√(17 - 8 * cos α) - 1)) ∧
      IsGreatest {l | ∃ α ∈ Set.Ico 0 (2 * π), IsL α l} 4 := by
  sorry

/-- (2) 直線 PQ の傾き m の最大値は √3/3。 -/
theorem part2 :
    IsGreatest {m | ∃ P ∈ C₁, ∃ Q ∈ C₂, HasSlope line[ℝ, P, Q] m} (√3 / 3) := by
  sorry

/-- (3) 直線 PR の傾き m' の最大値は 2 + √3。 -/
theorem part3 :
    IsGreatest {m' | ∃ P Q R S, Setting P Q R S ∧ HasSlope line[ℝ, P, R] m'} (2 + √3) := by
  sorry

/-- (4) 点 S の y 座標の最大値は 5 + √2 で，そのとき P(-2 - √2/2, √2/2)，Q(3, 0)。 -/
theorem part4 :
    IsGreatest yValues (5 + √2) ∧
      ∀ P Q, IsMaximizer P Q ↔ P = !₂[-2 - √2 / 2, √2 / 2] ∧ Q = !₂[3, 0] := by
  sorry

end NyushiMath.UEC.Y2026.Science.Problem03
