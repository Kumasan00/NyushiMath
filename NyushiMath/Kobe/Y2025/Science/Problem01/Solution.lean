module

public import Mathlib

/-!
# 神戸大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Science.Problem01

open Filter

/-- 関数 f(x) = |x³ - x|。 -/
def f (x : ℝ) : ℝ := |x ^ 3 - x|

/-- 関数 g(x) = k(x + 1)。 -/
def g (k x : ℝ) : ℝ := k * (x + 1)

/-- 曲線 C: y = f(x)。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = f p.1}

/-- 直線 ℓ: y = g(x)。 -/
def ℓ (k : ℝ) : Set (ℝ × ℝ) := {p | p.2 = g k p.1}

/-- (1) C は y 軸対称で，点 (-1, 0)，(0, 0)，(1, 0) を通り，x < -1 および 0 < x < 1 では
y = -x³ + x，-1 < x < 0 および x > 1 では y = x³ - x のグラフに一致する。f が極大となるのは
x = ±1/√3 のときだけで，極小となるのは x = -1，0，1 のときだけであり，x → ±∞ で f(x) → ∞。 -/
theorem part1 :
    (∀ x, f (-x) = f x) ∧ f (-1) = 0 ∧ f 0 = 0 ∧ f 1 = 0 ∧
      (∀ x ∈ Set.Iio (-1) ∪ Set.Ioo 0 1, f x = -x ^ 3 + x) ∧
      (∀ x ∈ Set.Ioo (-1) 0 ∪ Set.Ioi 1, f x = x ^ 3 - x) ∧
      {x | IsLocalMax f x} = {-(1 / Real.sqrt 3), 1 / Real.sqrt 3} ∧
      {x | IsLocalMin f x} = {-1, 0, 1} ∧
      Tendsto f atTop atTop ∧ Tendsto f atBot atTop := by
  sorry

/-- (2) C と ℓ がちょうど4つの共有点をもつのは k = 1/4 のときである。 -/
theorem part2 (k : ℝ) : (C ∩ ℓ k).encard = 4 ↔ k = 1 / 4 := by
  sorry

end NyushiMath.Kobe.Y2025.Science.Problem01
