module

public import Mathlib

/-!
# 九州大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/LateScience/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.LateScience.Problem05

open Complex ComplexConjugate Real

/-- 図形 C：z z̄ - (1 - i)z - (1 + i)z̄ - 2 = 0 を満たす複素数 z 全体。 -/
def C : Set ℂ := {z | z * conj z - (1 - I) * z - (1 + I) * conj z - 2 = 0}

/-- (1) 図形 C は点 1 + i を中心とする半径 2 の円周である。 -/
theorem part1 : C = {z | ‖z - (1 + I)‖ = 2} := by
  sorry

/-- z が C 上にあるとき iz - 1 + i ≠ 0（偏角が定まる）。 -/
theorem I_mul_add_ne_zero {z : ℂ} (hz : z ∈ C) : I * z - 1 + I ≠ 0 := by
  sorry

/-- (2) z が C 上を動くとき，iz - 1 + i の偏角の範囲は π/2 ≤ arg ≤ π である
（Mathlib の arg は -π < arg ≤ π にとるが，この範囲は 0 ≤ arg < 2π にとっても同じ）。 -/
theorem part2 (θ : ℝ) : (∃ z ∈ C, arg (I * z - 1 + I) = θ) ↔ θ ∈ Set.Icc (π / 2) π := by
  sorry

/-- 点 P の表す複素数 α = -1 - i。 -/
def α : ℂ := -1 - I

/-- 3点 p，q，r を頂点とする正三角形：3辺の長さが等しく，三角形なので辺の長さは正
（このとき3点は相異なる）。 -/
def IsEquilateral (p q r : ℂ) : Prop :=
  0 < dist p q ∧ dist p q = dist q r ∧ dist q r = dist r p

/-- (3) の対象：β，γ が C 上にあるときの，P(α)，Q(β)，R(γ) を頂点とする正三角形の辺の長さ
全体。 -/
def sideLengths : Set ℝ :=
  {L | ∃ β γ, β ∈ C ∧ γ ∈ C ∧ IsEquilateral α β γ ∧ dist α β = L}

/-- (3) 考えられる正三角形の辺の長さは √6 - √2，√6 + √2 である。 -/
theorem part3 : sideLengths = {√6 - √2, √6 + √2} := by
  sorry

end NyushiMath.Kyushu.Y2026.LateScience.Problem05
