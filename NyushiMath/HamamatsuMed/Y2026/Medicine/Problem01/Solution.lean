module

public import Mathlib

/-!
# 浜松医科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2026/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2026.Medicine.Problem01

open MeasureTheory

/-- 曲線 y = e^(-x)。 -/
def expCurve : Set (ℝ × ℝ) := {p | p.2 = Real.exp (-p.1)}

/-- 曲線 y = -log x（x > 0）。 -/
def logCurve : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.2 = -Real.log p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 境界になる曲線・直線の和集合：y = e^(-x)，y = -log x，x 軸，y 軸。 -/
def boundary : Set (ℝ × ℝ) := expCurve ∪ logCurve ∪ xAxis ∪ yAxis

/-- (3) の対象：y = e^(-x)，y = -log x，x 軸および y 軸で囲まれた部分。どの境界の上にもない点の
うち，境界を横切らずに行ける範囲（境界の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary ∧ Bornology.IsBounded (connectedComponentIn boundaryᶜ p)}

/-- (1) 方程式 e^(-x) = x はただ1つの解をもつ。 -/
theorem part1 : ∃! x : ℝ, Real.exp (-x) = x := by
  sorry

/-- (2) (1) の解を α とする。x > α のとき，e^(-x) > -log x。 -/
theorem part2 {α : ℝ} (hα : Real.exp (-α) = α) {x : ℝ} (hx : α < x) :
    Real.exp (-x) > -Real.log x := by
  sorry

/-- (3) 囲まれた部分は，0 ≦ x ≦ α で 0 ≦ y ≦ e^(-x)，α ≦ x ≦ 1 で 0 ≦ y ≦ -log x の部分であり，
その面積は -α² - 2α + 2。 -/
theorem part3 {α : ℝ} (hα : Real.exp (-α) = α) :
    region = {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc 0 (Real.exp (-p.1))} ∪
        {p | p.1 ∈ Set.Icc α 1 ∧ p.2 ∈ Set.Icc 0 (-Real.log p.1)} ∧
      (volume region).toReal = -α ^ 2 - 2 * α + 2 := by
  sorry

/-- (4) (-3 + √17)/2 < α。 -/
theorem part4 {α : ℝ} (hα : Real.exp (-α) = α) : (-3 + √17) / 2 < α := by
  sorry

end NyushiMath.HamamatsuMed.Y2026.Medicine.Problem01
