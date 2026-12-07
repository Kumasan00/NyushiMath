module

public import Mathlib

/-!
# 東北大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Humanities.Problem03

open RealInnerProductSpace

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 平面上の三角形 OAB で，a→ = OA→，b→ = OB→ について |a→| = √2，|b→| = √5，a→ · b→ = 1。 -/
def Triangle (O A B : Plane) : Prop :=
  AffineIndependent ℝ ![O, A, B] ∧ ‖A - O‖ = √2 ∧ ‖B - O‖ = √5 ∧ ⟪A - O, B - O⟫ = 1

/-- 0 < s < 1，0 < t < 1 で，D は辺 OA を s : (1 - s) に内分する点，E は辺 OB を t : (1 - t) に
内分する点。 -/
def IsDE (s t : ℝ) (O A B D E : Plane) : Prop :=
  s ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1 ∧ D = AffineMap.lineMap O A s ∧ E = AffineMap.lineMap O B t

/-- F は線分 AE と線分 BD の交点で，2つの線分は F において直交している。 -/
def IsF (A B D E F : Plane) : Prop :=
  F ∈ segment ℝ A E ∧ F ∈ segment ℝ B D ∧ ⟪E - A, D - B⟫ = 0

/-- 問題の設定：点 D，E，F。 -/
def Setting (s t : ℝ) (O A B D E F : Plane) : Prop := IsDE s t O A B D E ∧ IsF A B D E F

/-- (3) の対象：平面上の点 P で |OP→|² + 2 FP→ · AB→ = 4 を満たすもの全体。 -/
def locus (O A B F : Plane) : Set Plane := {P | ‖P - O‖ ^ 2 + 2 * ⟪P - F, B - A⟫ = 4}

/-- (1) t = (1 - 2s)/(5 - s) であり，s のとりうる値の範囲は 0 < s < 1/2。 -/
theorem part1 {O A B : Plane} (h : Triangle O A B) :
    (∀ s t D E F, Setting s t O A B D E F → t = (1 - 2 * s) / (5 - s)) ∧
      ∀ s, (∃ t D E F, Setting s t O A B D E F) ↔ s ∈ Set.Ioo 0 (1 / 2) := by
  sorry

/-- (2) OF→ = {s(s + 4)a→ + (1 - s)(1 - 2s)b→}/(2s² - 2s + 5)。 -/
theorem part2 {O A B : Plane} (h : Triangle O A B) {s t : ℝ} {D E F : Plane}
    (hs : Setting s t O A B D E F) :
    F - O = (s * (s + 4) / (2 * s ^ 2 - 2 * s + 5)) • (A - O) +
      ((1 - s) * (1 - 2 * s) / (2 * s ^ 2 - 2 * s + 5)) • (B - O) := by
  sorry

/-- (3) P の全体が半径 3 の円をなすための必要十分条件は OF→ · (b→ - a→) = 0 であり，
このとき s = 2/7。 -/
theorem part3 {O A B : Plane} (h : Triangle O A B) :
    (∀ s t D E F, Setting s t O A B D E F →
        ((∃ c, locus O A B F = Metric.sphere c 3) ↔ ⟪F - O, (B - O) - (A - O)⟫ = 0)) ∧
      ∀ s, (∃ t D E F, Setting s t O A B D E F ∧ ⟪F - O, (B - O) - (A - O)⟫ = 0) ↔ s = 2 / 7 := by
  sorry

end NyushiMath.Tohoku.Y2026.Humanities.Problem03
