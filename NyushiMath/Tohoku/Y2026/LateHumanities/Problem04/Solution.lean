module

public import Mathlib

/-!
# 東北大学 2026年度入試 後期 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/LateHumanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.LateHumanities.Problem04

open MeasureTheory

/-- f(x) = 6x³ - 15x² + 8x - 15。 -/
def f (x : ℝ) : ℝ := 6 * x ^ 3 - 15 * x ^ 2 + 8 * x - 15

/-- g(x) = -16x²。 -/
def g (x : ℝ) : ℝ := -16 * x ^ 2

/-- 曲線 C: y = f(x)。 -/
def C : Set (ℝ × ℝ) := {X | X.2 = f X.1}

/-- 放物線 C': y = g(x)。 -/
def C' : Set (ℝ × ℝ) := {X | X.2 = g X.1}

/-- 点 (t, f(t)) における曲線 C の接線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- 直線 ℓ：点 (0, f(0)) における曲線 C の接線。 -/
noncomputable def ℓ : Set (ℝ × ℝ) := tangent 0

/-- ℓ の方程式が y = ax + b である。 -/
def IsEqOfℓ (a b : ℝ) : Prop := {X : ℝ × ℝ | X.2 = a * X.1 + b} = ℓ

/-- 点 P(p, f(p)) は直線 ℓ と曲線 C の共有点のうち，点 (0, f(0)) と異なるもの。 -/
def IsP (p : ℝ) : Prop := (p, f p) ∈ ℓ ∩ C ∧ (p, f p) ≠ (0, f 0)

/-- 点 Q(q, g(q)) は直線 ℓ と放物線 C' の共有点のうち，x 座標が正のもの。 -/
def IsQ (q : ℝ) : Prop := (q, g q) ∈ ℓ ∩ C' ∧ 0 < q

/-- (1) a = 8，b = -15，p = 5/2，q = 3/4。 -/
theorem part1 :
    (∀ a b, IsEqOfℓ a b ↔ a = 8 ∧ b = -15) ∧ (∀ p, IsP p ↔ p = 5 / 2) ∧
      ∀ q, IsQ q ↔ q = 3 / 4 := by
  sorry

/-- (2) 曲線 C と曲線 C' の共有点は点 (1, -16) のみ。 -/
theorem part2 : C ∩ C' = {(1, -16)} := by
  sorry

/-- 連立不等式 x ≥ 0，y ≤ ax + b，y ≥ f(x)，y ≤ g(x) の表す領域。 -/
def region (a b : ℝ) : Set (ℝ × ℝ) :=
  {X | 0 ≤ X.1 ∧ X.2 ≤ a * X.1 + b ∧ f X.1 ≤ X.2 ∧ X.2 ≤ g X.1}

/-- (3) ℓ の方程式が y = ax + b のとき，連立不等式の表す領域の面積 S は 29/12。 -/
theorem part3 (a b : ℝ) (hab : IsEqOfℓ a b) : (volume (region a b)).toReal = 29 / 12 := by
  sorry

end NyushiMath.Tohoku.Y2026.LateHumanities.Problem04
