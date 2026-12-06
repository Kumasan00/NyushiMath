module

public import Mathlib

/-!
# 東北大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem05

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 球面 S：原点 O を中心とする半径 1 の球面。 -/
noncomputable def S : Set Space := Metric.sphere 0 1

/-- 点 N(0, 0, 1)。 -/
def N : Space := !₂[0, 0, 1]

/-- xy 平面：z 座標が 0 の点全体。 -/
def xyPlane : Set Space := {X | X 2 = 0}

/-- 点 P は N とは異なる球面 S 上の点。 -/
def IsP (P : Space) : Prop := P ∈ S ∧ P ≠ N

/-- 直線 ℓ：点 P と点 N を通る直線。 -/
noncomputable def ℓ (P : Space) : AffineSubspace ℝ Space := line[ℝ, P, N]

/-- 点 Q は直線 ℓ と xy 平面との交点。 -/
def IsQ (P Q : Space) : Prop := Q ∈ ℓ P ∧ Q ∈ xyPlane

/-- 直線 m：xy 平面上の点 (p, q, 0) と点 N を通る直線。 -/
noncomputable def m (p q : ℝ) : AffineSubspace ℝ Space := line[ℝ, !₂[p, q, 0], N]

/-- 平面 α：点 (0, 0, 1/2) を通り，ベクトル (3, 4, 5) に直交する平面。 -/
noncomputable def α : AffineSubspace ℝ Space :=
  AffineSubspace.mk' !₂[0, 0, 1 / 2] (ℝ ∙ !₂[3, 4, 5])ᗮ

/-- xy 平面上の，中心 C，半径 r の円周：xy 平面上の点で C からの距離が r であるもの全体。 -/
def xyCircle (C : Space) (r : ℝ) : Set Space := {X | X ∈ xyPlane ∧ dist X C = r}

/-- (1) P(a, b, c) のとき，Q の座標は (a/(1 - c), b/(1 - c), 0)。 -/
theorem part1 {a b c : ℝ} (hP : IsP !₂[a, b, c]) (Q : Space) :
    IsQ !₂[a, b, c] Q ↔ Q = !₂[a / (1 - c), b / (1 - c), 0] := by
  sorry

/-- (2) 直線 m と球面 S の N 以外の交点の座標は
(2p/(p² + q² + 1), 2q/(p² + q² + 1), (p² + q² - 1)/(p² + q² + 1))。 -/
theorem part2 (p q : ℝ) (R : Space) :
    R ∈ m p q ∧ R ∈ S ∧ R ≠ N ↔
      R = !₂[2 * p / (p ^ 2 + q ^ 2 + 1), 2 * q / (p ^ 2 + q ^ 2 + 1),
        (p ^ 2 + q ^ 2 - 1) / (p ^ 2 + q ^ 2 + 1)] := by
  sorry

/-- (3) 点 P が平面 α と球面 S の交わりを動くとき，点 Q は xy 平面上のある円周上を動く。 -/
theorem part3 :
    ∃ C ∈ xyPlane, ∃ r : ℝ, 0 < r ∧
      ∀ P Q, IsP P → P ∈ α → IsQ P Q → Q ∈ xyCircle C r := by
  sorry

end NyushiMath.Tohoku.Y2025.Science.Problem05
