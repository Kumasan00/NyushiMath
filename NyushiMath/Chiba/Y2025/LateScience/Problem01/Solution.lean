module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem01

open MeasureTheory

/-- 関数 f(x) = x⁴ + x³。 -/
def f (x : ℝ) : ℝ := x ^ 4 + x ^ 3

/-- 曲線 C：関数 y = f(x) のグラフ。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 曲線 C の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- (1) の対象：-1 ≤ x ≤ 0 の範囲における C の接線の傾き f'(x) が最大となるような x 全体。 -/
noncomputable def slopeMaximizers : Set ℝ :=
  {x | x ∈ Set.Icc (-1) 0 ∧ IsGreatest (deriv f '' Set.Icc (-1) 0) (deriv f x)}

/-- 点 (a, f(a)) における接線と C で囲まれた図形（(1) の答え a = -1/2 を代入）：C 上にも接線上にも
ない点のうち，C と接線を横切らずに行ける範囲（C と接線の和集合の補集合の連結成分）が有界であるもの
全体の閉包（囲まれた部分は境界を含む）。 -/
noncomputable def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ C ∪ tangent (-1 / 2) ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ tangent (-1 / 2))ᶜ p)}

/-- (1) -1 ≤ x ≤ 0 の範囲で C の接線の傾きが最大となる x はただ1つで，a = -1/2。 -/
theorem part1 : slopeMaximizers = {-1 / 2} := by
  sorry

/-- (2) 点 (a, f(a)) における接線と C で囲まれた図形の面積は 1/20。 -/
theorem part2 : (volume region).toReal = 1 / 20 := by
  sorry

end NyushiMath.Chiba.Y2025.LateScience.Problem01
