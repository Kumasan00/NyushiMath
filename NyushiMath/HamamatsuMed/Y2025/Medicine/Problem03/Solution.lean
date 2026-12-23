module

public import Mathlib

/-!
# 浜松医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/HamamatsuMed/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.HamamatsuMed.Y2025.Medicine.Problem03

open MeasureTheory Real

/-- 関数 f(x) = x^{3/2}（x ≧ 0 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := x ^ (3 / 2 : ℝ)

/-- L(a) = ∫₀ᵃ √(1 + (f'(x))²) dx。f の定義域は x ≧ 0 なので，f' は x ≧ 0 の範囲での導関数
（x = 0 では右側微分係数）。 -/
noncomputable def L (a : ℝ) : ℝ := ∫ x in 0..a, √(1 + derivWithin f (Set.Ici 0) x ^ 2)

/-- 関数 g(x) = ||2 - x| - 1| - 1。 -/
def g (x : ℝ) : ℝ := |(|2 - x| - 1)| - 1

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- y = g(x) のグラフ。 -/
def graphG : Set Plane := {p | p 1 = g (p 0)}

/-- 曲線 y = x^{2/3}（x ≧ 0）。 -/
def curve : Set Plane := {p | 0 ≤ p 0 ∧ p 1 = p 0 ^ (2 / 3 : ℝ)}

/-- y = x^{2/3}（x ≧ 0）と y = g(x) で囲まれた領域：2つの曲線のどちらの上にもない点のうち，
2つの曲線の和集合の補集合で属する連結成分が有界なもの全体の閉包（囲まれた領域は境界を含む）。 -/
def region : Set Plane :=
  closure {p | p ∉ curve ∪ graphG ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ graphG)ᶜ p)}

/-- (1) L(a) = (8/27){(1 + 9a/4)^{3/2} - 1}。 -/
theorem part1 (a : ℝ) (ha : 0 < a) :
    L a = 8 / 27 * ((1 + 9 * a / 4) ^ (3 / 2 : ℝ) - 1) := by
  sorry

/-- (2) y = g(x) のグラフは，点 (1, -1)，(2, 0)，(3, -1) をこの順に線分でつなぎ，(1, -1) から
傾き -1 の半直線を左へ，(3, -1) から傾き 1 の半直線を右へ延ばした折れ線。 -/
theorem part2 :
    graphG = {p : Plane | p 0 ≤ 1 ∧ p 1 - (-1) = -1 * (p 0 - 1)} ∪
      segment ℝ !₂[1, -1] !₂[2, 0] ∪ segment ℝ !₂[2, 0] !₂[3, -1] ∪
      {p : Plane | 3 ≤ p 0 ∧ p 1 - (-1) = 1 * (p 0 - 3)} := by
  sorry

/-- (3) y = x^{2/3}（x ≧ 0）と y = g(x) で囲まれた領域の境界線の長さ（境界の1次元ハウスドルフ測度）は
(8/27)(10√10 - 1) + 8√2。 -/
theorem part3 :
    μH[1] (frontier region) = ENNReal.ofReal (8 / 27 * (10 * √10 - 1) + 8 * √2) := by
  sorry

end NyushiMath.HamamatsuMed.Y2025.Medicine.Problem03
