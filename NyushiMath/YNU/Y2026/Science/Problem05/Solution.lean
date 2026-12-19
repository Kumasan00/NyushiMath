module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Science.Problem05

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = 5 log(x² + 1) + 3x（実数全体で定義。真数は x² + 1 > 0）。 -/
noncomputable def f (x : ℝ) : ℝ := 5 * log (x ^ 2 + 1) + 3 * x

/-- 曲線 C：y = f(x)。 -/
def curve : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 点 A の条件：A は C の変曲点のうち，x 座標が負であるもの。 -/
def IsA (A : ℝ × ℝ) : Prop := IsInflectionPoint f A ∧ A.1 < 0

/-- 曲線 y = f(x) の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 ℓ：y = -2x + 5 log 2 - 5（(2) の答えを代入）。 -/
noncomputable def ell : Set (ℝ × ℝ) := {X | X.2 = -2 * X.1 + 5 * log 2 - 5}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- C，ℓ および y 軸で囲まれた部分：C 上にも ℓ 上にも y 軸上にもない点のうち，C，ℓ，y 軸を
横切らずに行ける範囲（C，ℓ，y 軸の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∪ ell ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ ell ∪ yAxis)ᶜ p)}

/-- 囲まれた部分の面積。 -/
noncomputable def area : ℝ := (volume region).toReal

/-- C の変曲点のうち x 座標が負であるもの A がただ1つ存在する。 -/
theorem existsUnique_isA : ∃! A, IsA A := by
  sorry

/-- (1) f は x < -3 と x > -1/3 で増加し，-3 < x < -1/3 で減少する。極大となるのは x = -3 だけで
極大値は 5 log 10 - 9 > 0，極小となるのは x = -1/3 だけで極小値は 5 log(10/9) - 1 < 0。
C は x < -1 と x > 1 で上に凸，-1 < x < 1 で下に凸で，変曲点は (-1, 5 log 2 - 3)，
(1, 5 log 2 + 3) の 2 点。C は原点を通り，x → -∞ で f(x) → -∞，x → ∞ で f(x) → ∞。 -/
theorem part1 :
    StrictMonoOn f (Set.Iio (-3)) ∧ StrictAntiOn f (Set.Ioo (-3) (-1 / 3)) ∧
      StrictMonoOn f (Set.Ioi (-1 / 3)) ∧
      {x | IsLocalMax f x} = {-3} ∧ f (-3) = 5 * log 10 - 9 ∧ 0 < 5 * log 10 - 9 ∧
      {x | IsLocalMin f x} = {-1 / 3} ∧ f (-1 / 3) = 5 * log (10 / 9) - 1 ∧
      5 * log (10 / 9) - 1 < 0 ∧
      StrictConcaveOn ℝ (Set.Iio (-1)) f ∧ StrictConvexOn ℝ (Set.Ioo (-1) 1) f ∧
      StrictConcaveOn ℝ (Set.Ioi 1) f ∧
      {Q | IsInflectionPoint f Q} = {(-1, 5 * log 2 - 3), (1, 5 * log 2 + 3)} ∧
      f 0 = 0 ∧ Tendsto f atBot atBot ∧ Tendsto f atTop atTop := by
  sorry

/-- (2) ℓ の方程式は y = -2x + 5 log 2 - 5。 -/
theorem part2 (A : ℝ × ℝ) (hA : IsA A) :
    tangent A.1 = {X | X.2 = -2 * X.1 + 5 * log 2 - 5} := by
  sorry

/-- (3) C，ℓ および y 軸で囲まれた部分の面積は 5(π - 3)/2。 -/
theorem part3 : area = 5 / 2 * (π - 3) := by
  sorry

end NyushiMath.YNU.Y2026.Science.Problem05
