module

public import Mathlib

/-!
# 一橋大学 2025年度入試 後期 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem03

open EuclideanGeometry

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 平面上に △OAB がある（O, A, B は三角形の3頂点）。 -/
def IsTriangle (O A B : Plane) : Prop := AffineIndependent ℝ ![O, A, B]

/-- ∠AOM = ∠MON = ∠NOB = (1/3)∠AOB。 -/
def Trisect (O A B M N : Plane) : Prop :=
  ∠ A O M = ∠ M O N ∧ ∠ M O N = ∠ N O B ∧ ∠ N O B = 1 / 3 * ∠ A O B

/-- OA→ · OB→ : OM→ · OB→ : ON→ · OB→ = 1 : 2 : 3。 -/
def DotRatio (O A B M N : Plane) : Prop :=
  ∃ s ≠ 0, inner ℝ (A - O) (B - O) = s ∧ inner ℝ (M - O) (B - O) = 2 * s ∧
    inner ℝ (N - O) (B - O) = 3 * s

/-- 設定：△OAB の辺 AB 上の点 M, N が上の2条件を満たす。 -/
def Setting (O A B M N : Plane) : Prop :=
  IsTriangle O A B ∧ M ∈ segment ℝ A B ∧ N ∈ segment ℝ A B ∧ Trisect O A B M N ∧
    DotRatio O A B M N

/-- (1) OM→ = (1/2) OA→ + (1/2) ON→。 -/
theorem part1 {O A B M N : Plane} (h : Setting O A B M N) :
    M - O = (1 / 2 : ℝ) • (A - O) + (1 / 2 : ℝ) • (N - O) := by
  sorry

/-- (2) ON→ = (3/7) OA→ + (4/7) OB→。 -/
theorem part2 {O A B M N : Plane} (h : Setting O A B M N) :
    N - O = (3 / 7 : ℝ) • (A - O) + (4 / 7 : ℝ) • (B - O) := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem03
