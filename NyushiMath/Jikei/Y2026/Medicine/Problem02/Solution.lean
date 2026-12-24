module

public import Mathlib

/-!
# 東京慈恵会医科大学 2026年度入試 医学科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2026/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2026.Medicine.Problem02

open MeasureTheory Filter Topology Real

/-- 関数 f_n(x) = e^(-nx) + x - 1。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := exp (-n * x) + x - 1

/-- 曲線 y = f_n(x)。 -/
def curve (n : ℕ) : Set (ℝ × ℝ) := {p | p.2 = f n p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 曲線 y = f_n(x) と x 軸で囲まれた部分：曲線上にも x 軸上にもない点のうち，曲線と x 軸を
横切らずに行ける範囲（曲線と x 軸の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (n : ℕ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve n ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (curve n ∪ xAxis)ᶜ p)}

/-- 囲まれた部分の面積 S_n（問題文では n ≥ 2。極限をとるので n = 0, 1 での値は影響しない）。 -/
noncomputable def S (n : ℕ) : ℝ := (volume (region n)).toReal

/-- n → ∞ のとき S_n → 1/2。 -/
theorem main : Tendsto S atTop (𝓝 (1 / 2)) := by
  sorry

end NyushiMath.Jikei.Y2026.Medicine.Problem02
