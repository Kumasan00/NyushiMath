module

public import Mathlib

/-!
# 神戸大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2025.Humanities.Problem01

/-- 関数 f(x) = 2x³ + ax² - 1。(1) で方程式 f(x) = 0 の解を複素数の範囲で求めるため，実数でも
複素数でも使えるように環 R 上で定義する。 -/
def f {R : Type*} [CommRing R] (a x : R) : R := 2 * x ^ 3 + a * x ^ 2 - 1

/-- (1) 方程式 f(x) = 0 が x = -1 を解にもつのは a = 3 のときに限り，そのとき（前半の答えを
代入）方程式 f(x) = 0 の解は（複素数の範囲で）x = -1，1/2 である。 -/
theorem part1 :
    (∀ a : ℝ, f a (-1) = 0 ↔ a = 3) ∧ {z : ℂ | f 3 z = 0} = {-1, 1 / 2} := by
  sorry

/-- (2) a = 3（(1) の答えを代入）のとき，f が極大値をとるのは x = -1 のときだけで極大値は 0，
極小値をとるのは x = 0 のときだけで極小値は -1。 -/
theorem part2 :
    {x : ℝ | IsLocalMax (f 3) x} = {-1} ∧ {x : ℝ | IsLocalMin (f 3) x} = {0} ∧
      f (3 : ℝ) (-1) = 0 ∧ f (3 : ℝ) 0 = -1 := by
  sorry

/-- (3) 方程式 f(x) = 0 が異なる3つの実数解をもつのは a > 3 のときである。 -/
theorem part3 (a : ℝ) : {x : ℝ | f a x = 0}.encard = 3 ↔ 3 < a := by
  sorry

end NyushiMath.Kobe.Y2025.Humanities.Problem01
