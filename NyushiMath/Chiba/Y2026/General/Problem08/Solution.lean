module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第8問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem08/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem08

open MeasureTheory Set Real

/-- 曲線 y = sin x（0 ≤ x ≤ π/2）。 -/
def curve : Set (ℝ × ℝ) := {p | p.1 ∈ Icc 0 (π / 2) ∧ p.2 = sin p.1}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 直線 y = 1。 -/
def line : Set (ℝ × ℝ) := {p | p.2 = 1}

/-- 図形 D：曲線 y = sin x（0 ≤ x ≤ π/2），y 軸，直線 y = 1 のいずれの上にもない点のうち，
これらを横切らずに行ける範囲（3つの和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた図形は境界を含む）。 -/
def D : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve ∪ yAxis ∪ line ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ yAxis ∪ line)ᶜ p)}

/-- D を直線 x = t のまわりに1回転させてできる立体：座標平面を座標空間の平面 z = 0 とみなし，
D の点 (x, y) を直線 x = t（z = 0）のまわりに角 θ だけ回転した点
(t + (x - t) cos θ, y, (x - t) sin θ) 全体。 -/
def solid (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D, ∃ θ : ℝ, q = (t + (p.1 - t) * cos θ, p.2, (p.1 - t) * sin θ)}

/-- 立体の体積 V。 -/
noncomputable def V (t : ℝ) : ℝ := (volume (solid t)).toReal

/-- (1) 0 ≤ t ≤ π/2 のとき，V = 2π(t²/2 - t + sin t + π²/8 - πt/2 - 1 - t cos 2t + sin 2t)
（0 ≤ t ≤ π/4），V = 2π(t²/2 - t + sin t)（π/4 < t ≤ π/2）。 -/
theorem part1 (t : ℝ) (ht : t ∈ Icc 0 (π / 2)) :
    V t = 2 * π *
      (if t ≤ π / 4 then
        t ^ 2 / 2 - t + sin t + π ^ 2 / 8 - π * t / 2 - 1 - t * cos (2 * t) + sin (2 * t)
      else t ^ 2 / 2 - t + sin t) := by
  sorry

/-- (2) t が 0 ≤ t ≤ π/2 の範囲を動くとき，V が最小となる t の値はただ1つである。 -/
theorem part2 : ∃! t, t ∈ Icc 0 (π / 2) ∧ ∀ s ∈ Icc 0 (π / 2), V t ≤ V s := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem08
