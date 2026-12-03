module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 理工学系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem02

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 直線 ℓ：点 (0, 0, 1) を通り (1, -1, 0) を方向ベクトルとする直線。 -/
noncomputable def ℓ : AffineSubspace ℝ Space := AffineSubspace.mk' !₂[0, 0, 1] (ℝ ∙ !₂[1, -1, 0])

/-- 直線 m：点 (1, 0, 3) を通り (0, 1, -2) を方向ベクトルとする直線。 -/
noncomputable def m : AffineSubspace ℝ Space := AffineSubspace.mk' !₂[1, 0, 3] (ℝ ∙ !₂[0, 1, -2])

/-- (1) の条件：P は ℓ 上の点，Q は m 上の点で，直線 PQ は直線 ℓ と直線 m に垂直。 -/
def Cond (P Q : Space) : Prop :=
  P ∈ ℓ ∧ Q ∈ m ∧ line[ℝ, P, Q].direction ⟂ ℓ.direction ∧ line[ℝ, P, Q].direction ⟂ m.direction

/-- 点 A = (t, -t, 1)。 -/
def A (t : ℝ) : Space := !₂[t, -t, 1]

/-- 点 B = (2 + t + sin t, -2 - t - sin t, 1)。 -/
noncomputable def B (t : ℝ) : Space := !₂[2 + t + Real.sin t, -2 - t - Real.sin t, 1]

/-- 点 C = (1, t, 3 - 2t)。 -/
def C (t : ℝ) : Space := !₂[1, t, 3 - 2 * t]

/-- 点 D = (1, 2 + t + cos t, -1 - 2t - 2cos t)。 -/
noncomputable def D (t : ℝ) : Space := !₂[1, 2 + t + Real.cos t, -1 - 2 * t - 2 * Real.cos t]

/-- 四面体 ABCD（4点 A, B, C, D の凸包）の体積 V(t)。 -/
noncomputable def V (t : ℝ) : ℝ :=
  (volume (convexHull ℝ ({A t, B t, C t, D t} : Set Space))).toReal

/-- (1) P(1/9, -1/9, 1)，Q(1, 7/9, 13/9) で，PQ = 4/3。 -/
theorem part1 :
    (∀ P Q, Cond P Q ↔ P = !₂[1 / 9, -1 / 9, 1] ∧ Q = !₂[1, 7 / 9, 13 / 9]) ∧
      dist (!₂[1 / 9, -1 / 9, 1] : Space) !₂[1, 7 / 9, 13 / 9] = 4 / 3 := by
  sorry

/-- (2) V(0) = 4。 -/
theorem part2 : V 0 = 4 := by
  sorry

/-- (3) t ≥ 0 における V(t) の最大値は (9 + 4√2)/3，最小値は (9 - 4√2)/3。 -/
theorem part3 :
    IsGreatest (V '' Set.Ici 0) ((9 + 4 * √2) / 3) ∧
      IsLeast (V '' Set.Ici 0) ((9 - 4 * √2) / 3) := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem02
