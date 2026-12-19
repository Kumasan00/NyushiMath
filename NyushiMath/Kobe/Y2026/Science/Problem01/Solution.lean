module

public import Mathlib
public import NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders.Solution

/-!
# 神戸大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Science/Problem01/README.md)

(1)(2) は文系 第2問 (1)(2) と共通。設定と証明は `NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders` にある。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Science.Problem01

open NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders Polynomial

/-- (1) r(x) が 0 である確率は 1/216。 -/
theorem part1 : prob (fun (a, b, c) ↦ r a b c = 0) = 1 / 216 :=
  Common.DicePolynomialRemainders.part1

/-- (2) r(x) が 0 でなく，かつ，r(x) の次数が 0 である確率は 5/216。 -/
theorem part2 : prob (fun (a, b, c) ↦ r a b c ≠ 0 ∧ (r a b c).natDegree = 0) = 5 / 216 :=
  Common.DicePolynomialRemainders.part2

/-- (3) 方程式 g(x) = 0 が有理数の解をもつ確率は 1/6。 -/
theorem part3 : prob (fun (_, _, c) ↦ ∃ x : ℚ, (g c).eval (x : ℝ) = 0) = 1 / 6 := by
  sorry

/-- (4) r(x) の次数が 1 であり，かつ，g(x) が r(x) で割り切れる確率は 1/54。 -/
theorem part4 : prob (fun (a, b, c) ↦ (r a b c).natDegree = 1 ∧ r a b c ∣ g c) = 1 / 54 := by
  sorry

end NyushiMath.Kobe.Y2026.Science.Problem01
