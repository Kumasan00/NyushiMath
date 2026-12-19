module

public import Mathlib
public import NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders.Solution

/-!
# 神戸大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Humanities/Problem02/README.md)

(1)(2) は理系 第1問 (1)(2) と共通。設定と証明は `NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders` にある。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Humanities.Problem02

open NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders Polynomial

/-- (1) r(x) が 0 である確率は 1/216。 -/
theorem part1 : prob (fun (a, b, c) ↦ r a b c = 0) = 1 / 216 :=
  Common.DicePolynomialRemainders.part1

/-- (2) r(x) が 0 でなく，かつ，r(x) の次数が 0 である確率は 5/216。 -/
theorem part2 : prob (fun (a, b, c) ↦ r a b c ≠ 0 ∧ (r a b c).natDegree = 0) = 5 / 216 :=
  Common.DicePolynomialRemainders.part2

/-- (3) r(0) が奇数である確率は 1/2。 -/
theorem part3 : prob (fun (a, b, c) ↦ ∃ n : ℤ, Odd n ∧ (r a b c).eval 0 = n) = 1 / 2 := by
  sorry

/-- (4) r(0) が奇数であり，かつ，r(1) が偶数である確率は 3/8。 -/
theorem part4 :
    prob (fun (a, b, c) ↦ (∃ n : ℤ, Odd n ∧ (r a b c).eval 0 = n) ∧
      ∃ m : ℤ, Even m ∧ (r a b c).eval 1 = m) = 3 / 8 := by
  sorry

end NyushiMath.Kobe.Y2026.Humanities.Problem02
