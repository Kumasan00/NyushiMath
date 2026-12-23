module

public import Mathlib

/-!
# 京都府立医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem03

open EuclideanGeometry MeasureTheory Real

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A，B，C を通る平面 H。 -/
noncomputable def H (A B C : Space) : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 同一直線上にない3点 A，B，C は AC cos∠BAC = BC cos∠ABC を満たす。 -/
def Base (A B C : Space) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist A C * cos (∠ B A C) = dist B C * cos (∠ A B C)

/-- P は H 上にない点で，PA = PB = PC を満たす。 -/
def IsP (A B C P : Space) : Prop :=
  P ∉ H A B C ∧ dist P A = dist P B ∧ dist P B = dist P C

/-- Q は点 P から平面 H に下ろした垂線と H の交点：Q は H 上にあり，PQ は H に垂直
（H の方向のすべてのベクトルと直交する）。 -/
def IsFoot (A B C P Q : Space) : Prop :=
  Q ∈ H A B C ∧ ∀ v ∈ (H A B C).direction, inner ℝ (Q - P) v = 0

/-- 問題の設定：3点 A，B，C と点 P，Q。 -/
def Setting (A B C P Q : Space) : Prop := Base A B C ∧ IsP A B C P ∧ IsFoot A B C P Q

/-- (3)(4) の設定：さらに AC = 2，∠APC = ∠ACB を満たす。 -/
def Setting' (A B C P Q : Space) : Prop :=
  Setting A B C P Q ∧ dist A C = 2 ∧ ∠ A P C = ∠ A C B

/-- X は △ABC の外心（3頂点を通る円の中心）：平面 ABC 上にあり，A，B，C から等距離にある。 -/
def IsCircumcenter (A B C X : Space) : Prop :=
  X ∈ H A B C ∧ dist X A = dist X B ∧ dist X B = dist X C

/-- 四面体 PABC（4点 P，A，B，C の凸包）の体積 V。 -/
noncomputable def V (A B C P : Space) : ℝ :=
  (volume (convexHull ℝ ({P, A, B, C} : Set Space))).toReal

/-- (4) の V/PA のとる値の集合。 -/
def ratios : Set ℝ := {r | ∃ A B C P Q, Setting' A B C P Q ∧ V A B C P / dist P A = r}

/-- (4) の対象：V/PA が最大となるときの θ = ∠ABC の値の集合。 -/
def maximizers : Set ℝ :=
  {θ | ∃ A B C P Q, Setting' A B C P Q ∧ ∠ A B C = θ ∧ IsGreatest ratios (V A B C P / dist P A)}

/-- π/4 < θ < π/2 のとき，(3)(4) の設定を満たし ∠ABC = θ となる点 A，B，C，P，Q が存在する。 -/
theorem exists_setting' {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 4) (π / 2)) :
    ∃ A B C P Q, Setting' A B C P Q ∧ ∠ A B C = θ := by
  sorry

/-- 問題の設定を満たす点 A，B，C，P，Q が存在する。 -/
theorem exists_setting : ∃ A B C P Q, Setting A B C P Q := by
  obtain ⟨A, B, C, P, Q, h, -⟩ :=
    exists_setting' (θ := π / 3) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact ⟨A, B, C, P, Q, h.1⟩

/-- (1) AC = BC。 -/
theorem part1 {A B C P Q : Space} (h : Setting A B C P Q) : dist A C = dist B C := by
  sorry

/-- (2) Q は △ABC の外心である。 -/
theorem part2 {A B C P Q : Space} (h : Setting A B C P Q) : IsCircumcenter A B C Q := by
  sorry

/-- (3) θ = ∠ABC とおくと，PA = 1/cos θ。 -/
theorem part3 {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q) (hθ : θ = ∠ A B C) :
    dist P A = 1 / cos θ := by
  sorry

/-- (4) V/PA の最大値は √2/3 で，そのときの θ の値は π/3。 -/
theorem part4 : IsGreatest ratios (√2 / 3) ∧ maximizers = {π / 3} := by
  sorry

end NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem03
