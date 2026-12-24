module

public import Mathlib

/-!
# 和歌山県立医科大学 2026年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2026/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2026.Medicine.Problem04

open Complex Real

/-- 複素数 w は実数である。 -/
def IsReal (w : ℂ) : Prop := ∃ x : ℝ, w = x

/-- (1) z + 1/z が実数となるような複素数 z（z ≠ 0）全体は，原点を中心とする半径 1 の円周と，
原点を除く実軸の和集合である。 -/
theorem part1 :
    {z : ℂ | z ≠ 0 ∧ IsReal (z + 1 / z)} = {z | ‖z‖ = 1} ∪ {z | z.im = 0 ∧ z ≠ 0} := by
  sorry

/-- (2) z - z² が実数となるような複素数 z 全体は，実軸と，実部が 1/2 の点を通る虚軸に平行な直線の
和集合である。 -/
theorem part2 : {z : ℂ | IsReal (z - z ^ 2)} = {z | z.im = 0} ∪ {z | z.re = 1 / 2} := by
  sorry

/-- (3) z + 1/z と z - z² がともに実数となるような複素数 z（z ≠ 0）は，1/2 ± (√3/2)i と 0 以外の
実数すべてである。 -/
theorem part3 :
    {z : ℂ | z ≠ 0 ∧ IsReal (z + 1 / z) ∧ IsReal (z - z ^ 2)} =
      {1 / 2 + √3 / 2 * I, 1 / 2 - √3 / 2 * I} ∪ {z | IsReal z ∧ z ≠ 0} := by
  sorry

/-- (4) z + 1/z = √3 となる複素数 z（z ≠ 0）と 1/z² の組 (z, 1/z²) は，極形式で
(cos(π/6) + i sin(π/6), cos(5π/3) + i sin(5π/3))，
(cos(11π/6) + i sin(11π/6), cos(π/3) + i sin(π/3)) の2組である。 -/
theorem part4 :
    {(z, w) : ℂ × ℂ | z ≠ 0 ∧ z + 1 / z = √3 ∧ w = 1 / z ^ 2} =
      {(Real.cos (π / 6) + Real.sin (π / 6) * I,
          Real.cos (5 * π / 3) + Real.sin (5 * π / 3) * I),
        (Real.cos (11 * π / 6) + Real.sin (11 * π / 6) * I,
          Real.cos (π / 3) + Real.sin (π / 3) * I)} := by
  sorry

end NyushiMath.WakayamaMed.Y2026.Medicine.Problem04
