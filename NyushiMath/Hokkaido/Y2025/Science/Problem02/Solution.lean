module

public import Mathlib

/-!
# 北海道大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem02

open MeasureTheory

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 円 C₁: x² + y² = 1（原点 O を中心とする半径 1 の円）。 -/
noncomputable def C₁ : Set Plane := Metric.sphere O 1

/-- 直線 ℓ が点 P から C₁ に引いた接線で，その接点が Q である：ℓ は P を通る直線で，
C₁ との共有点が Q だけ。 -/
def IsTangentFrom (P Q : Plane) (ℓ : AffineSubspace ℝ Plane) : Prop :=
  Module.finrank ℝ ℓ.direction = 1 ∧ P ∈ ℓ ∧ (ℓ : Set Plane) ∩ C₁ = {Q}

/-- 設定：点 P(p, q) から C₁ に引いた 2 本の接線 ℓ₁，ℓ₂ の接点がそれぞれ Q₁，Q₂。 -/
def Setting (p q : ℝ) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane) : Prop :=
  IsTangentFrom !₂[p, q] Q₁ ℓ₁ ∧ IsTangentFrom !₂[p, q] Q₂ ℓ₂ ∧ ℓ₁ ≠ ℓ₂

/-- p² + q² > 1 のとき，点 P(p, q) から C₁ に 2 本の接線を引くことができる。 -/
theorem exists_setting {p q : ℝ} (h : 1 < p ^ 2 + q ^ 2) :
    ∃ ℓ₁ ℓ₂ Q₁ Q₂, Setting p q ℓ₁ ℓ₂ Q₁ Q₂ := by
  sorry

/-- 直線 ℓ₁，ℓ₂，線分 OQ₁，OQ₂ の和集合（四角形を囲む直線と線分）。 -/
noncomputable def boundary (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane) : Set Plane :=
  (ℓ₁ : Set Plane) ∪ ℓ₂ ∪ segment ℝ O Q₁ ∪ segment ℝ O Q₂

/-- 直線 ℓ₁，ℓ₂，線分 OQ₁，OQ₂ で囲まれた四角形：これらの上にない点のうち，これらを横切らずに
行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は
境界を含む）。 -/
def region (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane) : Set Plane :=
  closure {X | X ∉ boundary ℓ₁ ℓ₂ Q₁ Q₂ ∧
    Bornology.IsBounded (connectedComponentIn (boundary ℓ₁ ℓ₂ Q₁ Q₂)ᶜ X)}

/-- 四角形の面積 S。 -/
noncomputable def area (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane) : ℝ :=
  (volume (region ℓ₁ ℓ₂ Q₁ Q₂)).toReal

/-- (1) S = √(p² + q² - 1)。 -/
theorem part1 (p q : ℝ) (h : 1 < p ^ 2 + q ^ 2) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (Q₁ Q₂ : Plane)
    (hs : Setting p q ℓ₁ ℓ₂ Q₁ Q₂) : area ℓ₁ ℓ₂ Q₁ Q₂ = √(p ^ 2 + q ^ 2 - 1) := by
  sorry

/-- 楕円 C₂: x²/2 + y²/3 = 1。 -/
def C₂ : Set Plane := {X | X 0 ^ 2 / 2 + X 1 ^ 2 / 3 = 1}

/-- (2) の対象：点 P(p, q) が C₂ の上を動くときの，(1) の四角形の面積 S のとりうる値。 -/
def areas : Set ℝ :=
  {S | ∃ p q ℓ₁ ℓ₂ Q₁ Q₂, !₂[p, q] ∈ C₂ ∧ Setting p q ℓ₁ ℓ₂ Q₁ Q₂ ∧ area ℓ₁ ℓ₂ Q₁ Q₂ = S}

/-- (2) S の最大値は √2，最小値は 1。 -/
theorem part2 : IsGreatest areas (√2) ∧ IsLeast areas 1 := by
  sorry

end NyushiMath.Hokkaido.Y2025.Science.Problem02
