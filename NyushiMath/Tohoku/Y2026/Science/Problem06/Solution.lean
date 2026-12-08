module

public import Mathlib

/-!
# 東北大学 2026年度入試 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem06

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- ある実数 a，b に対し OP→ = a OA→，OQ→ = b OB→，a|OA→|² = b|OB→|²。 -/
def VecCond (A B O P Q : Space) : Prop :=
  ∃ a b : ℝ, P - O = a • (A - O) ∧ Q - O = b • (B - O) ∧ a * ‖A - O‖ ^ 2 = b * ‖B - O‖ ^ 2

/-- 問題の設定：6 点 A，B，C，D，O，P は相異なり，5 点 A，B，C，D，P はある球面上にあり，
点 Q は直線 CD 上にあり，ある実数 a，b に対しベクトルの条件が成り立つ。 -/
def Setting (A B C D O P Q : Space) : Prop :=
  [A, B, C, D, O, P].Nodup ∧ EuclideanGeometry.Cospherical ({A, B, C, D, P} : Set Space) ∧
    Q ∈ line[ℝ, C, D] ∧ VecCond A B O P Q

/-- 平面 α：3 点 A，B，P が定める平面。 -/
noncomputable def α (A B P : Space) : AffineSubspace ℝ Space := affineSpan ℝ {A, B, P}

/-- (1) 点 Q は 3 点 A，B，P が定める平面 α 上にある。 -/
theorem part1 {A B C D O P Q : Space} (h : Setting A B C D O P Q) : Q ∈ α A B P := by
  sorry

/-- (2) 点 Q は点 C または点 D に等しい。 -/
theorem part2 {A B C D O P Q : Space} (h : Setting A B C D O P Q) : Q = C ∨ Q = D := by
  sorry

end NyushiMath.Tohoku.Y2026.Science.Problem06
