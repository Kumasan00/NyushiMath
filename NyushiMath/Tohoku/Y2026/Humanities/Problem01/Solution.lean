module

public import Mathlib
public import NyushiMath.Tohoku.Y2026.Common.ParabolaTangents.Solution

/-!
# 東北大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Humanities/Problem01/README.md)

理系 第1問と共通。設定と証明は `NyushiMath.Tohoku.Y2026.Common.ParabolaTangents` にある。
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Humanities.Problem01

open NyushiMath.Tohoku.Y2026.Common.ParabolaTangents

/-- (1) u > 0 のとき，C の接線で点 (u, u - 1) を通るものはちょうど 2 本ある。 -/
theorem part1 (u : ℝ) (hu : 0 < u) :
    {ℓ : Set Plane | (∃ t, ℓ = tangent t) ∧ A u ∈ ℓ}.encard = 2 :=
  Common.ParabolaTangents.part1 u hu

/-- (2) m は y 軸とただ 1 点で交わり，q(u) の最小値は 11/8，それを与える u の値は 1/4。 -/
theorem part2 :
    (∀ u, 0 < u → ∀ P₁ P₂, Cond u P₁ P₂ → ∃ X, m P₁ P₂ ∩ yAxis = {X}) ∧
      IsLeast qValues (11 / 8) ∧ ∀ u, IsMinimizer u ↔ u = 1 / 4 :=
  Common.ParabolaTangents.part2

end NyushiMath.Tohoku.Y2026.Humanities.Problem01
