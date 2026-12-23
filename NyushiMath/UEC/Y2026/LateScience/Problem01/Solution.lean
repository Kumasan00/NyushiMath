module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateScience.Problem01

open Real MeasureTheory

/-- 関数 f(x) = (log x/x)³（x > 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := (log x / x) ^ 3

/-- 点 Q は曲線 y = g(x) の変曲点：Q は曲線上の点で，Q の x 座標 a の左右で曲線の凹凸が
入れ替わる（ある ε > 0 について，a - ε < x < a で下に凸かつ a < x < a + ε で上に凸，または
その逆）。下に凸・上に凸は `StrictConvexOn`・`StrictConcaveOn` で表す。 -/
def IsInflectionPoint (g : ℝ → ℝ) (Q : ℝ × ℝ) : Prop :=
  Q.2 = g Q.1 ∧ ∃ ε > 0,
    (StrictConvexOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConcaveOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g) ∨
      (StrictConcaveOn ℝ (Set.Ioo (Q.1 - ε) Q.1) g ∧ StrictConvexOn ℝ (Set.Ioo Q.1 (Q.1 + ε)) g)

/-- 曲線 y = f(x)（x > 0）。 -/
def curve : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 直線 x = e。 -/
def lineE : Set (ℝ × ℝ) := {p | p.1 = exp 1}

/-- 曲線 y = f(x)，x 軸，直線 x = e で囲まれた領域 D：曲線・x 軸・直線のいずれの上にもない点の
うち，これらを横切らずに行ける範囲（和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def D : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∪ xAxis ∪ lineE ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ lineE)ᶜ p)}

/-- (1) f は x = e で極大値 1/e³ をとり，ほかに極大となる点はなく，極小となる点はない。 -/
theorem part1 :
    {x ∈ Set.Ioi 0 | IsLocalMax f x} = {exp 1} ∧ f (exp 1) = 1 / exp 1 ^ 3 ∧
      {x ∈ Set.Ioi 0 | IsLocalMin f x} = ∅ := by
  sorry

/-- (2) 曲線 y = f(x) の変曲点の x 座標は 1，e^{(7 - √17)/8}，e^{(7 + √17)/8}。 -/
theorem part2 :
    Prod.fst '' {Q | 0 < Q.1 ∧ IsInflectionPoint f Q} =
      {1, exp ((7 - √17) / 8), exp ((7 + √17) / 8)} := by
  sorry

/-- (3) I = ∫ log x/x³ dx = -(2 log x + 1)/(4x²) + C（C は積分定数）。 -/
theorem part3 (I : ℝ → ℝ) :
    (∀ x ∈ Set.Ioi 0, HasDerivAt I (log x / x ^ 3) x) ↔
      ∃ C, ∀ x ∈ Set.Ioi 0, I x = -(2 * log x + 1) / (4 * x ^ 2) + C := by
  sorry

/-- (4) D の面積は 3/8 - 19/(8e²)。 -/
theorem part4 : (volume D).toReal = 3 / 8 - 19 / (8 * exp 1 ^ 2) := by
  sorry

end NyushiMath.UEC.Y2026.LateScience.Problem01
