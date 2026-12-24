module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 理工学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem02

open EuclideanGeometry

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 問題の設定：α は平面で，O，A，B は α 上の点。OP = 2，OA = √2，OB = √3，
OP→・OB→ = OA→・OB→ = -2。 -/
def Setting (α : AffineSubspace ℝ Space) (P O A B : Space) : Prop :=
  Module.finrank ℝ α.direction = 2 ∧ O ∈ α ∧ A ∈ α ∧ B ∈ α ∧
    dist O P = 2 ∧ dist O A = √2 ∧ dist O B = √3 ∧
    inner ℝ (P - O) (B - O) = -2 ∧ inner ℝ (A - O) (B - O) = -2

/-- Q は線分 AB 上の点で，OQ→ と OB→ は垂直。 -/
def IsQ (O A B Q : Space) : Prop :=
  Q ∈ segment ℝ A B ∧ inner ℝ (Q - O) (B - O) = 0

/-- 点 P を通り平面 α に垂直な直線：P を通り，方向が α の方向の直交補空間であるもの。 -/
noncomputable def perpLine (α : AffineSubspace ℝ Space) (P : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' P α.directionᗮ

/-- (4) の H：点 P を通り平面 α に垂直な直線と α の交点。 -/
def IsH (α : AffineSubspace ℝ Space) (P H : Space) : Prop := H ∈ perpLine α P ∧ H ∈ α

/-- (5) の対象：点 P が平面 α 上にあるときの OP→・OA→ の値全体。 -/
def innerValues : Set ℝ :=
  {c | ∃ α P O A B, Setting α P O A B ∧ P ∈ α ∧ inner ℝ (P - O) (A - O) = c}

/-- 条件を満たす配置は，P が α 上にあるものも，α 上にないものも存在する。 -/
theorem exists_setting :
    (∃ α P O A B, Setting α P O A B ∧ P ∈ α) ∧ ∃ α P O A B, Setting α P O A B ∧ P ∉ α := by
  sorry

/-- 条件を満たすどの配置に対しても，点 Q が存在する。 -/
theorem exists_isQ {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    ∃ Q, IsQ O A B Q := by
  sorry

/-- 条件を満たすどの配置に対しても，点 H が存在する。 -/
theorem exists_isH {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    ∃ H, IsH α P H := by
  sorry

/-- (1) (キ) cos∠POB = -√3/3。 -/
theorem part1 {α : AffineSubspace ℝ Space} {P O A B : Space} (h : Setting α P O A B) :
    Real.cos (∠ P O B) = -√3 / 3 := by
  sorry

/-- (2) t = AQ/AB の値は 2/5。 -/
theorem part2 {α : AffineSubspace ℝ Space} {P O A B Q : Space} (h : Setting α P O A B)
    (hQ : IsQ O A B Q) : dist A Q / dist A B = 2 / 5 := by
  sorry

/-- (3) (ク) OQ = √6/5。 -/
theorem part3 {α : AffineSubspace ℝ Space} {P O A B Q : Space} (h : Setting α P O A B)
    (hQ : IsQ O A B Q) : dist O Q = √6 / 5 := by
  sorry

/-- (4) (ケ) OH→ は実数 k，l を用いて OH→ = kOQ→ + lOB→ と表すことができ，このとき l = -2/3。 -/
theorem part4 {α : AffineSubspace ℝ Space} {P O A B Q H : Space} (h : Setting α P O A B)
    (hQ : IsQ O A B Q) (hH : IsH α P H) :
    (∃ k l : ℝ, H - O = k • (Q - O) + l • (B - O)) ∧
      ∀ k l : ℝ, H - O = k • (Q - O) + l • (B - O) → l = -2 / 3 := by
  sorry

/-- (5) (コ) 0，(サ) 8/3：点 P が平面 α 上にあるときの OP→・OA→ の値は 0 と 8/3 の2つ（どちらも
実際にとる）で，点 P が平面 α 上にあるのは，OP→・OA→ の値が 0 または 8/3 のときである。 -/
theorem part5 :
    innerValues = {0, 8 / 3} ∧
      ∀ α P O A B, Setting α P O A B →
        (P ∈ α ↔ inner ℝ (P - O) (A - O) = 0 ∨ inner ℝ (P - O) (A - O) = 8 / 3) := by
  sorry

end NyushiMath.Keio.Y2026.SciEng.Problem02
