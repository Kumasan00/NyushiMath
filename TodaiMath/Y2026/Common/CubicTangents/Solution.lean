module

public import Mathlib

/-!
# 三次曲線の接線（2026年度入試 理科 第4問 (1)(2)・文科 第4問 (2)(3)）

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Common/CubicTangents/README.md)

C 上の点はその x 座標で表す（原点 O は x = 0）。
-/

@[expose] public section

namespace TodaiMath.Y2026.Common.CubicTangents

open Real

/-- 曲線 C: y = x³ - kx。 -/
def curve (k x : ℝ) : ℝ := x ^ 3 - k * x

/-- C の x = t における接線の傾き 3t² - k。 -/
def slope (k t : ℝ) : ℝ := 3 * t ^ 2 - k

/-- C の x = t における接線。 -/
def tangent (k t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = slope k t * (X.1 - t) + curve k t}

/-- 傾き m₁, m₂ の2直線のなす角（0 以上 π/2 以下）。傾き m の直線の傾斜角は arctan m。 -/
noncomputable def lineAngle (m₁ m₂ : ℝ) : ℝ :=
  min |arctan m₁ - arctan m₂| (π - |arctan m₁ - arctan m₂|)

/-- 条件 (∗)：O, P, Q は相異なり，O, P, Q における接線はどの2本も交わり，なす角はすべて π/3。 -/
def Cond (k p q : ℝ) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧
    slope k 0 ≠ slope k p ∧ slope k 0 ≠ slope k q ∧ slope k p ≠ slope k q ∧
    lineAngle (slope k 0) (slope k p) = π / 3 ∧ lineAngle (slope k 0) (slope k q) = π / 3 ∧
    lineAngle (slope k p) (slope k q) = π / 3

/-- O, P, Q における接線で囲まれる三角形の面積 S。3本が1点で交わるときは 0。 -/
noncomputable def area (k p q : ℝ) : ℝ :=
  (MeasureTheory.volume (convexHull ℝ
    ((tangent k 0 ∩ tangent k p) ∪ (tangent k 0 ∩ tangent k q) ∪
      (tangent k p ∩ tangent k q)))).toReal

/-- 理科 (1)・文科 (2)：条件 (∗) を満たす P, Q が存在する k の範囲は k > √3/3。 -/
theorem part1 (k : ℝ) : (∃ p q, Cond k p q) ↔ k ∈ Set.Ioi (√3 / 3) := by
  sorry

/-- 理科 (2)・文科 (3)：S の最大値 M と最小値 m が M = 4m を満たすのは k = 5√3/12。 -/
theorem part2 (k : ℝ) (hk : √3 / 3 < k) :
    (∃ M m, IsGreatest {S | ∃ p q, Cond k p q ∧ area k p q = S} M ∧
        IsLeast {S | ∃ p q, Cond k p q ∧ area k p q = S} m ∧ M = 4 * m) ↔
      k = 5 * √3 / 12 := by
  sorry

end TodaiMath.Y2026.Common.CubicTangents
