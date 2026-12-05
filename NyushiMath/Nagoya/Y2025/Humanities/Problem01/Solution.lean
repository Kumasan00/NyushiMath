module

public import Mathlib

/-!
# 名古屋大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2025.Humanities.Problem01

open MeasureTheory Set

/-- 放物線 y = f(x) = x² + bx + c。 -/
def f (b c x : ℝ) : ℝ := x ^ 2 + b * x + c

/-- r = (1 + t)/2 · p + (1 - t)/2 · q。 -/
noncomputable def r (p q t : ℝ) : ℝ := (1 + t) / 2 * p + (1 - t) / 2 * q

/-- s = (1 - t)/2 · p + (1 + t)/2 · q。 -/
noncomputable def s (p q t : ℝ) : ℝ := (1 - t) / 2 * p + (1 + t) / 2 * q

/-- 仮定：放物線 y = f(x) が 2 点 (p, 0)，(q, 0) を通り（p < q），t は 0 < t ≤ 1 をみたす。 -/
def Cond (b c p q t : ℝ) : Prop :=
  f b c p = 0 ∧ f b c q = 0 ∧ p < q ∧ 0 < t ∧ t ≤ 1

/-- 放物線 y = f(x)，直線 x = r，x = s，および x 軸が囲む領域：x 座標が r と s の間にあり，
x 軸（y = 0）と y = f(x) の間にある点全体。 -/
def region (b c p q t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.1 ∈ uIcc (r p q t) (s p q t) ∧ X.2 ∈ uIcc 0 (f b c X.1)}

/-- (1) q - s = r - p = (1 - t)√(b² - 4c)/2，s + r = -b，s - r = t√(b² - 4c)。 -/
theorem part1 :
    ∀ b c p q t : ℝ, Cond b c p q t →
      q - s p q t = (1 - t) * √(b ^ 2 - 4 * c) / 2 ∧
        r p q t - p = (1 - t) * √(b ^ 2 - 4 * c) / 2 ∧
        s p q t + r p q t = -b ∧
        s p q t - r p q t = t * √(b ^ 2 - 4 * c) := by
  sorry

/-- (2) sr = (b² - t²(b² - 4c))/4，s² + r² = (b² + t²(b² - 4c))/2。 -/
theorem part2 :
    ∀ b c p q t : ℝ, Cond b c p q t →
      s p q t * r p q t = (b ^ 2 - t ^ 2 * (b ^ 2 - 4 * c)) / 4 ∧
        s p q t ^ 2 + r p q t ^ 2 = (b ^ 2 + t ^ 2 * (b ^ 2 - 4 * c)) / 2 := by
  sorry

/-- (3) 領域の面積は (3t - t³)(b² - 4c)^{3/2}/12。 -/
theorem part3 :
    ∀ b c p q t : ℝ, Cond b c p q t →
      volume (region b c p q t) = ENNReal.ofReal ((3 * t - t ^ 3) * √(b ^ 2 - 4 * c) ^ 3 / 12) := by
  sorry

end NyushiMath.Nagoya.Y2025.Humanities.Problem01
