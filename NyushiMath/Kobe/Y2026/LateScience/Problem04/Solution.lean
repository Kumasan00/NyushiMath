module

public import Mathlib

/-!
# 神戸大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.LateScience.Problem04

open MeasureTheory Set Real

/-- 関数 y = 1 - (2/π)|π/2 - x|（0 ≤ x ≤ π で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 1 - 2 / π * |π / 2 - x|

/-- C₁：y = 1 - (2/π)|π/2 - x|（0 ≤ x ≤ π）のグラフ。 -/
def C₁ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 π ∧ p.2 = f p.1}

/-- C₂：y = sin x（0 ≤ x ≤ π）のグラフ。 -/
def C₂ : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 π ∧ p.2 = sin p.1}

/-- C₁ と C₂ で囲まれた部分：C₁ 上にも C₂ 上にもない点のうち，C₁ と C₂ を横切らずに行ける範囲
（C₁ と C₂ の和集合の補集合の連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region : Set (ℝ × ℝ) :=
  closure {p | p ∉ C₁ ∪ C₂ ∧ Bornology.IsBounded (connectedComponentIn (C₁ ∪ C₂)ᶜ p)}

/-- 囲まれた部分を直線 x = π/2 の周りに1回転してできる立体：座標平面を座標空間の平面 z = 0 と
みなし，囲まれた部分の点 (x, y) を直線 x = π/2（z = 0）の周りに角 θ だけ回転した点
(π/2 + (x - π/2) cos θ, y, (x - π/2) sin θ) 全体。 -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ region, ∃ θ : ℝ, q = (π / 2 + (p.1 - π / 2) * cos θ, p.2, (p.1 - π / 2) * sin θ)}

/-- (1) C₁ は (0, 0)，(π/2, 1)，(π, 0) を順に結ぶ折れ線である。C₂ は直線 x = π/2 に関して対称で，
0 ≤ x ≤ π/2 で増加，π/2 ≤ x ≤ π で減少し，上に凸である。C₁ と C₂ の共有点は (0, 0)，(π/2, 1)，
(π, 0) の3点で，その間（0 < x < π/2，π/2 < x < π）では C₂ が C₁ より上にある。 -/
theorem part1 :
    C₁ = segment ℝ (0, 0) (π / 2, 1) ∪ segment ℝ (π / 2, 1) (π, 0) ∧
      (∀ x ∈ Icc 0 π, sin (π - x) = sin x) ∧
      StrictMonoOn sin (Icc 0 (π / 2)) ∧ StrictAntiOn sin (Icc (π / 2) π) ∧
      StrictConcaveOn ℝ (Icc 0 π) sin ∧
      C₁ ∩ C₂ = {(0, 0), (π / 2, 1), (π, 0)} ∧
      ∀ x ∈ Ioo 0 (π / 2) ∪ Ioo (π / 2) π, f x < sin x := by
  sorry

/-- (2) C₁ と C₂ で囲まれた部分の面積は 2 - π/2。 -/
theorem part2 : (volume region).toReal = 2 - π / 2 := by
  sorry

/-- (3) C₁ と C₂ で囲まれた部分を直線 x = π/2 の周りに1回転してできる立体の体積は
π² - 2π - π³/12。 -/
theorem part3 : (volume solid).toReal = π ^ 2 - 2 * π - π ^ 3 / 12 := by
  sorry

end NyushiMath.Kobe.Y2026.LateScience.Problem04
