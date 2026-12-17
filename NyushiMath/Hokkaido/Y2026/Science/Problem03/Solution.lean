module

public import Mathlib

/-!
# 北海道大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem03

open Complex ComplexConjugate Real

/-- 原点 O を中心とする半径 1 の円 C。 -/
def C : Set ℂ := {z | ‖z‖ = 1}

/-- (1) C 上の点 α が |α + ᾱ| = |α - ᾱ| を満たし，偏角 θ が π/2 < θ < π を満たすのは
α = (-1 + i)/√2 のときに限る（Mathlib の arg は -π < arg ≤ π にとるが，この範囲は
0 ≤ arg < 2π にとっても同じ）。 -/
theorem part1 (α : ℂ) :
    (α ∈ C ∧ ‖α + conj α‖ = ‖α - conj α‖ ∧ arg α ∈ Set.Ioo (π / 2) π) ↔
      α = (-1 + I) / √2 := by
  sorry

/-- (2) の β の条件：虚部が正で β³ = 1。 -/
def IsBeta (β : ℂ) : Prop := 0 < β.im ∧ β ^ 3 = 1

/-- 虚部が正で β³ = 1 を満たす β が存在する。 -/
theorem exists_isBeta : ∃ β, IsBeta β := by
  sorry

/-- (2) z が β を除く C 上を動くとき，w(z - β) = 1 を満たす点 w が描く図形は，
w = u + vi として直線 u + √3 v = 1 の全体。 -/
theorem part2 (β : ℂ) (hβ : IsBeta β) :
    {w : ℂ | ∃ z ∈ C \ {β}, w * (z - β) = 1} = {w | w.re + √3 * w.im = 1} := by
  sorry

end NyushiMath.Hokkaido.Y2026.Science.Problem03
