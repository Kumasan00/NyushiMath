module

public import Mathlib

/-!
# 神戸大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem02

open Real MeasureTheory

/-- 関数 f(x) = sin(log x) cos(log x)（1 ≤ x ≤ e^π で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := sin (log x) * cos (log x)

/-- y = f(x) のグラフ（1 ≤ x ≤ e^π の範囲）。 -/
def graph : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc 1 (exp π) ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y = f(x) のグラフと x 軸で囲まれた部分：グラフ上にも x 軸上にもない点のうち，グラフと
x 軸を横切らずに行ける範囲（グラフと x 軸の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ graph ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (graph ∪ xAxis)ᶜ p)}

/-- (1) f(x) = 0 となるのは x = 1，e^{π/2}，e^π のときだけで，f は 1 ≤ x ≤ e^{π/4} で増加，
e^{π/4} ≤ x ≤ e^{3π/4} で減少，e^{3π/4} ≤ x ≤ e^π で増加し，x = e^{π/4} で極大値 1/2，
x = e^{3π/4} で極小値 -1/2 をとる。 -/
theorem part1 :
    {x ∈ Set.Icc 1 (exp π) | f x = 0} = {1, exp (π / 2), exp π} ∧
      StrictMonoOn f (Set.Icc 1 (exp (π / 4))) ∧
      StrictAntiOn f (Set.Icc (exp (π / 4)) (exp (3 * π / 4))) ∧
      StrictMonoOn f (Set.Icc (exp (3 * π / 4)) (exp π)) ∧
      IsLocalMax f (exp (π / 4)) ∧ f (exp (π / 4)) = 1 / 2 ∧
      IsLocalMin f (exp (3 * π / 4)) ∧ f (exp (3 * π / 4)) = -1 / 2 := by
  sorry

/-- (2) y = f(x) のグラフと x 軸で囲まれた部分のうち，y ≥ 0 である部分の面積は (e^{π/2} + 1)/5。 -/
theorem part2 : (volume (region ∩ {p | 0 ≤ p.2})).toReal = (exp (π / 2) + 1) / 5 := by
  sorry

end NyushiMath.Kobe.Y2026.Science.Problem02
