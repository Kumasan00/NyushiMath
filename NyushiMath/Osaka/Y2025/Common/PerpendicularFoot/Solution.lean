module

public import Mathlib

/-!
# 三角形 OAB と垂線の足（大阪大学 2025年度入試 理系・文系 第1問）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Common/PerpendicularFoot/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Common.PerpendicularFoot

open EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 平面上の三角形 OAB で，∠AOB は鋭角，OA = 3，OB = t。 -/
def Triangle (t : ℝ) (O A B : Plane) : Prop :=
  AffineIndependent ℝ ![O, A, B] ∧ ∠ A O B < π / 2 ∧ dist O A = 3 ∧ dist O B = t

/-- C は点 A から直線 OB に下ろした垂線と直線 OB の交点で，OC = 1。 -/
def IsC (O A B C : Plane) : Prop :=
  C ∈ line[ℝ, O, B] ∧ inner ℝ (C - A) (B - O) = 0 ∧ dist O C = 1

/-- P は線分 AB を 2 : 1 に内分する点。 -/
def IsP (A B P : Plane) : Prop := P = AffineMap.lineMap A B (2 / 3 : ℝ)

/-- R は点 A から直線 OP に下ろした垂線と直線 OB の交点。 -/
def IsR (O A B P R : Plane) : Prop :=
  R ∈ line[ℝ, O, B] ∧ inner ℝ (R - A) (P - O) = 0

/-- 問題の設定：三角形 OAB と点 C, P, R。 -/
def Setting (t : ℝ) (O A B C P R : Plane) : Prop :=
  Triangle t O A B ∧ IsC O A B C ∧ IsP A B P ∧ IsR O A B P R

/-- (1) OA→ · OB→ = t。 -/
theorem part1 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    inner ℝ (A - O) (B - O) = t := by
  sorry

/-- (2) OR = (2t + 9)/(2t + 1)。 -/
theorem part2 {t : ℝ} {O A B C P R : Plane} (h : Setting t O A B C P R) :
    dist O R = (2 * t + 9) / (2 * t + 1) := by
  sorry

/-- (3) 点 R が線分 OB の中点 M と B を結ぶ線分 MB 上にあるような t の範囲は
(1 + √73)/4 ≤ t ≤ (3 + 3√17)/4。 -/
theorem part3 (t : ℝ) :
    (∃ O A B C P R : Plane, Setting t O A B C P R ∧ R ∈ segment ℝ (midpoint ℝ O B) B) ↔
      t ∈ Set.Icc ((1 + √73) / 4) ((3 + 3 * √17) / 4) := by
  sorry

end NyushiMath.Osaka.Y2025.Common.PerpendicularFoot
