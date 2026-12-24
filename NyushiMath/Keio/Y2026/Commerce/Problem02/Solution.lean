module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 商学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Commerce/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Commerce.Problem02

open EuclideanGeometry

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
noncomputable def O : Space := !₂[0, 0, 0]

/-- 点 A(3, 0, 0)。 -/
noncomputable def A : Space := !₂[3, 0, 0]

/-- 点 B(2/3, 2/3, 1/3)。 -/
noncomputable def B : Space := !₂[2 / 3, 2 / 3, 1 / 3]

/-- 点 C(2, 1, 2)。 -/
noncomputable def C : Space := !₂[2, 1, 2]

/-- 点 P：OP→ = s OB→ となる点。 -/
noncomputable def P (s : ℝ) : Space := O + s • (B - O)

/-- 点 Q：OQ→ = t OC→ となる点。 -/
noncomputable def Q (t : ℝ) : Space := O + t • (C - O)

/-- (i) (25)(26) OB→ と OC→ のなす角 θ について cos θ = 8/9。 -/
theorem part1 : Real.cos (∠ B O C) = 8 / 9 := by
  sorry

/-- (ii) 3 点 O，B，C が定める平面上のすべての点 (x, y, z) が x - py - qz = 0 を満たすのは，
(27)(28) p = 2/3，(29)(30) q = 2/3 のときである。 -/
theorem part2 (p q : ℝ) :
    (∀ X ∈ affineSpan ℝ {O, B, C}, X 0 - p * X 1 - q * X 2 = 0) ↔ p = 2 / 3 ∧ q = 2 / 3 := by
  sorry

/-- (iii) (31)(32) |AP→| = √(s² - 4s + 9)。 -/
theorem part3 (s : ℝ) : dist A (P s) = √(s ^ 2 - 4 * s + 9) := by
  sorry

/-- (iv) |AP→| = |AQ→| となるのは，(33)(34) t = (1/3)s または (35)〜(38) t = -(1/3)s + 4/3 が
成り立つときである。 -/
theorem part4 (s t : ℝ) :
    dist A (P s) = dist A (Q t) ↔ t = 1 / 3 * s ∨ t = -(1 / 3) * s + 4 / 3 := by
  sorry

/-- (v) (39)〜(42) |PQ→| = √(s² - (16/3)st + 9t²)。 -/
theorem part5 (s t : ℝ) :
    dist (P s) (Q t) = √(s ^ 2 - 16 / 3 * s * t + 9 * t ^ 2) := by
  sorry

/-- (vi) |AP→| = |AQ→| = |PQ→| となる実数の組 (s, t) は
((10 - √37)/5, (10 + √37)/15)，((10 + √37)/5, (10 - √37)/15) の 2 つ。 -/
theorem part6 :
    {p : ℝ × ℝ | dist A (P p.1) = dist A (Q p.2) ∧ dist A (Q p.2) = dist (P p.1) (Q p.2)} =
      {((10 - √37) / 5, (10 + √37) / 15), ((10 + √37) / 5, (10 - √37) / 15)} := by
  sorry

end NyushiMath.Keio.Y2026.Commerce.Problem02
