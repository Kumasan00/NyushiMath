module

public import Mathlib

/-!
# 東京慈恵会医科大学 2026年度入試 医学科 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2026.Medicine.Problem04

open MeasureTheory Set

/-- 点 B(0, 2, 0)。 -/
def B : ℝ × ℝ × ℝ := (0, 2, 0)

/-- 点 C(0, 0, 2)。 -/
def C : ℝ × ℝ × ℝ := (0, 0, 2)

/-- 点 D(1, 1, 0)。 -/
def D : ℝ × ℝ × ℝ := (1, 1, 0)

/-- 点 E(0, 0, 1)。 -/
def E : ℝ × ℝ × ℝ := (0, 0, 1)

/-- 線分 OA（A(2, 0, 0)）上の動点 P(p, 0, 0)（0 ≤ p ≤ 2 で用いる）。 -/
def P (p : ℝ) : ℝ × ℝ × ℝ := (p, 0, 0)

/-- 点 Q の条件：Q は平面 PDE と直線 BC との（ただ 1 つの）交点。 -/
def IsQ (p : ℝ) (Q : ℝ × ℝ × ℝ) : Prop :=
  (affineSpan ℝ {P p, D, E} : Set (ℝ × ℝ × ℝ)) ∩ line[ℝ, B, C] = {Q}

/-- 図形 S：p が 0 ≤ p ≤ 2 の範囲を動くときに線分 PQ が通過してできる図形。 -/
def S : Set (ℝ × ℝ × ℝ) := {X | ∃ p ∈ Icc 0 2, ∃ Q, IsQ p Q ∧ X ∈ segment ℝ (P p) Q}

/-- 平面 x = 0。 -/
def planeX : Set (ℝ × ℝ × ℝ) := {X | X.1 = 0}

/-- 平面 z = 0。 -/
def planeZ : Set (ℝ × ℝ × ℝ) := {X | X.2.2 = 0}

/-- 立体 K：図形 S，平面 x = 0，平面 z = 0 のいずれの上にもない点のうち，これらを横切らずに行ける
範囲（3つの和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def K : Set (ℝ × ℝ × ℝ) :=
  closure {X | X ∉ S ∪ planeX ∪ planeZ ∧
    Bornology.IsBounded (connectedComponentIn (S ∪ planeX ∪ planeZ)ᶜ X)}

/-- 0 ≤ p ≤ 2 のとき，P，D，E は同一直線上になく（平面 PDE が定まり），平面 PDE と直線 BC は
ただ 1 点で交わる。 -/
theorem exists_isQ {p : ℝ} (hp : p ∈ Icc 0 2) :
    AffineIndependent ℝ ![P p, D, E] ∧ ∃ Q, IsQ p Q := by
  sorry

/-- K の x ≤ 2y をみたす部分の体積は 16/27。 -/
theorem main : (volume (K ∩ {X | X.1 ≤ 2 * X.2.1})).toReal = 16 / 27 := by
  sorry

end NyushiMath.Jikei.Y2026.Medicine.Problem04
