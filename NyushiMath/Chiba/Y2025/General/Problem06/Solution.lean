module

public import Mathlib

/-!
# 千葉大学 2025年度入試 文理共通 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem06

open EuclideanGeometry MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 D：y = log x (x > 0)。 -/
def D : Set Plane := {X | 0 < X 0 ∧ X 1 = Real.log (X 0)}

/-- 点 A(a, log a)。 -/
noncomputable def A (a : ℝ) : Plane := !₂[a, Real.log a]

/-- x 軸。 -/
def xAxis : Set Plane := {X | X 1 = 0}

/-- y 軸。 -/
def yAxis : Set Plane := {X | X 0 = 0}

/-- 曲線 D の点 A(a, log a) における接線：y = (log)'(a) (x - a) + log a。 -/
noncomputable def tangentD (a : ℝ) : Set Plane :=
  {X | X 1 = deriv Real.log a * (X 0 - a) + Real.log a}

/-- 設定：A(a, log a) は曲線 D 上の点，円 C の半径は r，C は y 軸に接し（共有点がただ1つ），
C は曲線 D と点 A で同一の接線を持ち（D の A での接線と C の共有点が A だけ），r < a。 -/
def IsSetting (a r : ℝ) (C : Sphere Plane) : Prop :=
  A a ∈ D ∧ C.radius = r ∧ (yAxis ∩ C).encard = 1 ∧ tangentD a ∩ C = {A a} ∧ r < a

/-- 曲線 D 上の任意の点 A(a, log a)（a > 0）に対し，条件を満たす r と円 C が存在する。 -/
theorem exists_isSetting {a : ℝ} (ha : 0 < a) : ∃ r, ∃ C : Sphere Plane, IsSetting a r C := by
  sorry

/-- (1) r = a√(1 + a²)/(1 + √(1 + a²))。 -/
theorem part1 (a r : ℝ) (C : Sphere Plane) (h : IsSetting a r C) :
    r = a * √(1 + a ^ 2) / (1 + √(1 + a ^ 2)) := by
  sorry

/-- (2) r > a/2。 -/
theorem part2 (a r : ℝ) (C : Sphere Plane) (h : IsSetting a r C) : a / 2 < r := by
  sorry

/-- 円 C の下半分：C の点のうち y 座標が中心の y 座標以下のもの（両端を含む）。 -/
def lowerHalf (C : Sphere Plane) : Set Plane := {X | X ∈ C ∧ X 1 ≤ C.center 1}

/-- 境界：x 軸，y 軸，円 C の下半分，曲線 D の和集合。 -/
def boundary (C : Sphere Plane) : Set Plane := xAxis ∪ yAxis ∪ lowerHalf C ∪ D

/-- x 軸，y 軸，円 C の下半分と曲線 D によって囲まれる領域：境界上にない点のうち，属する境界の
補集合の連結成分が有界であるもの全体の閉包（囲まれた領域は境界を含む）。 -/
def region (C : Sphere Plane) : Set Plane :=
  closure {p | p ∉ boundary C ∧ Bornology.IsBounded (connectedComponentIn (boundary C)ᶜ p)}

/-- (3) a = √3 のとき，領域の面積は 11√3/6 - 1 - 4π/9。 -/
theorem part3 (r : ℝ) (C : Sphere Plane) (h : IsSetting √3 r C) :
    (volume (region C)).toReal = 11 * √3 / 6 - 1 - 4 * π / 9 := by
  sorry

end NyushiMath.Chiba.Y2025.General.Problem06
