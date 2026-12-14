module

public import Mathlib

/-!
# 九州大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2025.Science.Problem04

open EuclideanGeometry MeasureTheory Metric Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 4点は中心 O から見て反時計回りに A，B，C，D の順に並ぶ：偏角（x 軸の正の向きから
反時計回りに測った角）a < b < c < d < a + 2π をもつ。 -/
def CCWOrder (O A B C D : Plane) : Prop :=
  ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧ d < a + 2 * π ∧
    A - O = !₂[cos a, sin a] ∧ B - O = !₂[cos b, sin b] ∧
    C - O = !₂[cos c, sin c] ∧ D - O = !₂[cos d, sin d]

/-- 中心 O，半径 1 の円周上に反時計回りに点 A，B，C，D を順にとり，線分 AD は直径
（O は AD の中点）で，AC = CD，AB = BC が成り立つ。 -/
def Setting (O A B C D : Plane) : Prop :=
  A ∈ sphere O 1 ∧ B ∈ sphere O 1 ∧ C ∈ sphere O 1 ∧ D ∈ sphere O 1 ∧
    CCWOrder O A B C D ∧ midpoint ℝ A D = O ∧ dist A C = dist C D ∧ dist A B = dist B C

/-- 問題の条件をみたす点 O，A，B，C，D が存在する。 -/
theorem exists_setting : ∃ O A B C D : Plane, Setting O A B C D := by
  sorry

/-- 線分 AC と線分 BD は交わる（(3) の交点 E が存在する）。 -/
theorem exists_inter {O A B C D : Plane} (h : Setting O A B C D) :
    ∃ E, E ∈ segment ℝ A C ∧ E ∈ segment ℝ B D := by
  sorry

/-- (1) ∠ACB = π/8（22.5°）。 -/
theorem part1 {O A B C D : Plane} (h : Setting O A B C D) : ∠ A C B = π / 8 := by
  sorry

/-- (2) BC = √(2 - √2)。 -/
theorem part2 {O A B C D : Plane} (h : Setting O A B C D) : dist B C = √(2 - √2) := by
  sorry

/-- (3) 線分 AC と線分 BD の交点を E とすると，三角形 BCE の面積は (3 - 2√2)/2。 -/
theorem part3 {O A B C D E : Plane} (h : Setting O A B C D)
    (hE : E ∈ segment ℝ A C ∧ E ∈ segment ℝ B D) :
    (volume (convexHull ℝ {B, C, E})).toReal = (3 - 2 * √2) / 2 := by
  sorry

end NyushiMath.Kyushu.Y2025.Science.Problem04
