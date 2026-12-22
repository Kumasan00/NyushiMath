module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateScience.Problem01

open Real Filter Topology MeasureTheory

/-- f の定義域：-π < x < π，x ≠ ±π/2。 -/
def domain : Set ℝ := {x | -π < x ∧ x < π ∧ x ≠ π / 2 ∧ x ≠ -(π / 2)}

/-- 関数 f(x) = 4cos x - 3(sin x + 1)/cos x（定義域 `domain` で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 4 * cos x - 3 * (sin x + 1) / cos x

/-- 0 < x < π/2 の範囲で f(x) = 0 となる x がただ1つ存在する（(1) の α）。 -/
theorem existsUnique_alpha : ∃! α, α ∈ Set.Ioo 0 (π / 2) ∧ f α = 0 := by
  sorry

/-- (1) 0 < α < π/2，f(α) = 0 ならば sin α = 1/4。 -/
theorem part1 (α : ℝ) (hα : α ∈ Set.Ioo 0 (π / 2)) (hf : f α = 0) : sin α = 1 / 4 := by
  sorry

/-- (2) lim_{x→-π/2} f(x) = 0。 -/
theorem part2 : Tendsto f (𝓝[≠] (-(π / 2))) (𝓝 0) := by
  sorry

/-- (3) 方程式 f'(x) = 0 の解は x = -5π/6，-π/6。 -/
theorem part3 : {x ∈ domain | deriv f x = 0} = {-(5 * π / 6), -(π / 6)} := by
  sorry

/-- (4) f は x = -5π/6 で極小値 -√3，x = -π/6 で極大値 √3 をとり，ほかに極値はない。 -/
theorem part4 :
    {x ∈ domain | IsLocalMin f x} = {-(5 * π / 6)} ∧ f (-(5 * π / 6)) = -√3 ∧
      {x ∈ domain | IsLocalMax f x} = {-(π / 6)} ∧ f (-(π / 6)) = √3 := by
  sorry

/-- x ≥ 0 の範囲の曲線 y = f(x)。 -/
def curve : Set (ℝ × ℝ) := {p | p.1 ∈ domain ∧ 0 ≤ p.1 ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- x ≥ 0 の範囲の曲線 y = f(x)，x 軸，y 軸で囲まれた部分：曲線・x 軸・y 軸の和集合の補集合の
連結成分のうち有界なものに属する点全体の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∪ xAxis ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ xAxis ∪ yAxis)ᶜ p)}

/-- (5) 面積は S = 1 + 3 log(3/4)。 -/
theorem part5 : (volume region).toReal = 1 + 3 * log (3 / 4) := by
  sorry

/-- (6) 方程式 4cos²θ - 3sin θ - 3 - k cos θ = 0 が -π < θ < π の範囲に異なる4個の実数解をもつ
のは，-√3 < k < -1，-1 < k < 0，0 < k < √3 のいずれかのとき。 -/
theorem part6 (k : ℝ) :
    {θ | θ ∈ Set.Ioo (-π) π ∧ 4 * cos θ ^ 2 - 3 * sin θ - 3 - k * cos θ = 0}.encard = 4 ↔
      k ∈ Set.Ioo (-√3) (-1) ∪ Set.Ioo (-1) 0 ∪ Set.Ioo 0 √3 := by
  sorry

end NyushiMath.UEC.Y2025.LateScience.Problem01
