module

public import Mathlib

/-!
# 東北大学 2025年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.LateScience.Problem05

open Complex EuclideanGeometry Real

/-- V₀V₁V₂V₃V₄ が正五角形：へこみのない五角形（各辺を通る直線に関して，残りの頂点がすべて
同じ側にある）で，辺の長さがすべて等しく，内角の大きさがすべて等しい。添字は mod 5 で考える。 -/
def IsRegularPentagon (V : Fin 5 → ℂ) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, V i, V (i + 1)].SSameSide (V j) (V k)) ∧
    (∀ i j, dist (V i) (V (i + 1)) = dist (V j) (V (j + 1))) ∧
    ∀ i j, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (j - 1)) (V j) (V (j + 1))

/-- 設定：A は複素数 1 を表す点で，ABCDE は単位円に内接する（5頂点が単位円周上にある）
正五角形。 -/
def Setting (A B C D E : ℂ) : Prop :=
  A = 1 ∧ IsRegularPentagon ![A, B, C, D, E] ∧
    ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧ ‖D‖ = 1 ∧ ‖E‖ = 1

/-- 求める対象：PA·PB·PC·PD·PE = 1 を満たす単位円周上の点 P を
P = cos θ + i sin θ（0 ≤ θ < 2π）と表したときの θ のとり得る値全体。 -/
def thetaValues (A B C D E : ℂ) : Set ℝ :=
  {θ | ∃ P : ℂ, ‖P‖ = 1 ∧ dist P A * dist P B * dist P C * dist P D * dist P E = 1 ∧
    P = Real.cos θ + I * Real.sin θ ∧ θ ∈ Set.Ico 0 (2 * π)}

/-- θ のとり得る値は π/15 + 2lπ/5，π/3 + 2lπ/5（l = 0, 1, 2, 3, 4）。 -/
theorem main (A B C D E : ℂ) (h : Setting A B C D E) :
    thetaValues A B C D E =
      {θ | ∃ l ∈ Finset.range 5,
        θ = π / 15 + 2 * (l : ℝ) * π / 5 ∨ θ = π / 3 + 2 * (l : ℝ) * π / 5} := by
  sorry

end NyushiMath.Tohoku.Y2025.LateScience.Problem05
