module

public import Mathlib

/-!
# 和歌山県立医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2026.Medicine.Problem01

open EuclideanGeometry MeasureTheory

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- △ABC：3点 A，B，C は一直線上になく，BC = a，CA = b，AB = c。 -/
def IsTriangle (a b c : ℝ) (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist B C = a ∧ dist C A = b ∧ dist A B = c

/-- 円 ω は △ABC の内接円で，辺 BC，辺 CA，辺 AB との接点がそれぞれ P，Q，R：3辺のそれぞれに，
その辺上の点で接する（辺を含む直線との共有点がただ1つで，それが辺上にある）。 -/
def IsIncircle (A B C : Plane) (ω : Sphere Plane) (P Q R : Plane) : Prop :=
  (P ∈ segment ℝ B C ∧ (line[ℝ, B, C] : Set Plane) ∩ ω = {P}) ∧
    (Q ∈ segment ℝ C A ∧ (line[ℝ, C, A] : Set Plane) ∩ ω = {Q}) ∧
    (R ∈ segment ℝ A B ∧ (line[ℝ, A, B] : Set Plane) ∩ ω = {R})

/-- 三角形 XYZ の面積（△ABC の面積 S，△PQR の面積 T に使う）。 -/
noncomputable def area (X Y Z : Plane) : ℝ := (volume (convexHull ℝ {X, Y, Z})).toReal

/-- 三角形の成立条件を満たす a，b，c に対して，BC = a，CA = b，AB = c である △ABC が存在する。 -/
theorem exists_isTriangle {a b c : ℝ} (ha : a < b + c) (hb : b < c + a) (hc : c < a + b) :
    ∃ A B C : Plane, IsTriangle a b c A B C := by
  sorry

/-- △ABC の内接円と，3辺との接点 P，Q，R が存在する。 -/
theorem exists_isIncircle {a b c : ℝ} {A B C : Plane} (h : IsTriangle a b c A B C) :
    ∃ ω P Q R, IsIncircle A B C ω P Q R := by
  sorry

/-- (1) T/S = (b + c - a)(c + a - b)(a + b - c)/(4abc) である。 -/
theorem part1 {a b c : ℝ} {A B C P Q R : Plane} {ω : Sphere Plane}
    (h : IsTriangle a b c A B C) (hω : IsIncircle A B C ω P Q R) :
    area P Q R / area A B C = (b + c - a) * (c + a - b) * (a + b - c) / (4 * a * b * c) := by
  sorry

/-- (2) の対象：a = t，b = c = 1 である △ABC の全体で t を動かしたときの T/S の値全体。 -/
def ratios : Set ℝ :=
  {x | ∃ t A B C ω P Q R,
    IsTriangle t 1 1 A B C ∧ IsIncircle A B C ω P Q R ∧ x = area P Q R / area A B C}

/-- (2) の対象：T/S が最大となる t 全体（a = t，b = c = 1 である △ABC での T/S の値が，(2) の値全体の
最大値になる t）。 -/
def maximizers : Set ℝ :=
  {t | ∃ A B C ω P Q R, IsTriangle t 1 1 A B C ∧ IsIncircle A B C ω P Q R ∧
    IsGreatest ratios (area P Q R / area A B C)}

/-- (2) a = t，b = c = 1 のとき，T/S の最大値は 1/4 で，それをとる t の値は t = 1 である。 -/
theorem part2 : IsGreatest ratios (1 / 4) ∧ maximizers = {1} := by
  sorry

end NyushiMath.WakayamaMed.Y2026.Medicine.Problem01
