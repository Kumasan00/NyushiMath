module

public import Mathlib

/-!
# 北海道大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem04

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := ℝ × ℝ × ℝ

/-- 原点 O。 -/
def O : Space := (0, 0, 0)

/-- 点 P(1, 0, 3)。 -/
def P : Space := (1, 0, 3)

/-- 点 Q(0, 2, 3)。 -/
def Q : Space := (0, 2, 3)

/-- 点 C(0, 0, h)。 -/
def C (h : ℝ) : Space := (0, 0, h)

/-- 3 点 C，P，Q を通る平面 α。 -/
noncomputable def α (h : ℝ) : AffineSubspace ℝ Space := affineSpan ℝ {C h, P, Q}
/-- A は α と x 軸との交点：A は α 上にあり，x 軸上（y 座標と z 座標が 0）にある。 -/
def IsA (h : ℝ) (A : Space) : Prop := A ∈ α h ∧ A.2.1 = 0 ∧ A.2.2 = 0

/-- B は α と y 軸との交点：B は α 上にあり，y 軸上（x 座標と z 座標が 0）にある。 -/
def IsB (h : ℝ) (B : Space) : Prop := B ∈ α h ∧ B.1 = 0 ∧ B.2.2 = 0

/-- 四面体 OABC（4 点 O，A，B，C の凸包）の体積 V。 -/
noncomputable def V (h : ℝ) (A B : Space) : ℝ :=
  (volume (convexHull ℝ ({O, A, B, C h} : Set Space))).toReal

/-- h > 3 のとき，α と x 軸との交点 A が存在する。 -/
theorem exists_isA {h : ℝ} (hh : 3 < h) : ∃ A, IsA h A := by
  sorry

/-- h > 3 のとき，α と y 軸との交点 B が存在する。 -/
theorem exists_isB {h : ℝ} (hh : 3 < h) : ∃ B, IsB h B := by
  sorry

/-- (1) A の x 座標は h/(h - 3)。 -/
theorem part1 {h : ℝ} (hh : 3 < h) {A : Space} (hA : IsA h A) : A.1 = h / (h - 3) := by
  sorry

/-- (2) V = h³/(3(h - 3)²)。 -/
theorem part2 {h : ℝ} (hh : 3 < h) {A B : Space} (hA : IsA h A) (hB : IsB h B) :
    V h A B = h ^ 3 / (3 * (h - 3) ^ 2) := by
  sorry

/-- (3) h が h > 3 を満たす実数全体を動くとき，V の最小値は 27/4。 -/
theorem part3 :
    IsLeast {v | ∃ h, 3 < h ∧ ∃ A B, IsA h A ∧ IsB h B ∧ V h A B = v} (27 / 4) := by
  sorry

end NyushiMath.Hokkaido.Y2026.Science.Problem04
