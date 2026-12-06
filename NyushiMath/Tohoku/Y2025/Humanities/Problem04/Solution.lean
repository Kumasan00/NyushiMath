module

public import Mathlib

/-!
# 東北大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Humanities.Problem04

open MeasureTheory

/-- 曲線 y = x(x - 2)²。 -/
def curve : Set (ℝ × ℝ) := {p | p.2 = p.1 * (p.1 - 2) ^ 2}

/-- 放物線 y = kx²。 -/
def parabola (k : ℝ) : Set (ℝ × ℝ) := {p | p.2 = k * p.1 ^ 2}

/-- 曲線と放物線で囲まれた部分：平面から2曲線を除いた集合の連結成分のうち，有界なもの全体。
境界の曲線は含めない（面積は変わらない）。 -/
def parts (k : ℝ) : Set (Set (ℝ × ℝ)) :=
  {U | (∃ p ∈ (curve ∪ parabola k)ᶜ, U = connectedComponentIn (curve ∪ parabola k)ᶜ p) ∧
    Bornology.IsBounded U}

/-- 問いの対象：囲まれた部分の面積がすべて等しい（2つの部分の面積が等しい）という k の条件。 -/
def EqualAreas (k : ℝ) : Prop := ∀ U ∈ parts k, ∀ V ∈ parts k, volume U = volume V

/-- k > 0 のとき，曲線と放物線で囲まれた部分はちょうど2つある。 -/
theorem parts_encard {k : ℝ} (hk : 0 < k) : (parts k).encard = 2 := by
  sorry

/-- 2つの部分の面積が等しくなるのは k = 3√2 - 4 のときに限る。 -/
theorem main {k : ℝ} (hk : 0 < k) : EqualAreas k ↔ k = 3 * Real.sqrt 2 - 4 := by
  sorry

end NyushiMath.Tohoku.Y2025.Humanities.Problem04
