module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem01

open Real Set

/-- 関数 f(x) = 8^x - (15/2)・4^x + (63/4)・2^x - 57/8。 -/
noncomputable def f (x : ℝ) : ℝ :=
  (8 : ℝ) ^ x - 15 / 2 * (4 : ℝ) ^ x + 63 / 4 * (2 : ℝ) ^ x - 57 / 8

/-- (2) の条件：a ≤ x ≤ b における f(x) の最大値が M = 3，最小値が m = -1 となる実数の組 (a, b) 全体
（(1) の答えを代入）。 -/
def pairs : Set (ℝ × ℝ) :=
  {p | IsGreatest (f '' Icc p.1 p.2) 3 ∧ IsLeast (f '' Icc p.1 p.2) (-1)}

/-- (2) の対象：(2) の条件を満たす組 (a, b) のうち，b - a が最小となる組全体。 -/
def minPairs : Set (ℝ × ℝ) :=
  {p ∈ pairs | ∀ q ∈ pairs, p.2 - p.1 ≤ q.2 - q.1}

/-- (1) f(x) の極大値は M = 3 だけ，極小値は m = -1 だけである。 -/
theorem part1 : f '' {x | IsLocalMax f x} = {3} ∧ f '' {x | IsLocalMin f x} = {-1} := by
  sorry

/-- (2) a ≤ x ≤ b における f(x) の最大値が M，最小値が m となる組 (a, b) のうち，b - a が最小となる組は
(a, b) = (log₂ 7 - 1, 2 log₂ 3 - 1) だけである。 -/
theorem part2 : minPairs = {(logb 2 7 - 1, 2 * logb 2 3 - 1)} := by
  sorry

end NyushiMath.Waseda.Y2026.SciEng.Problem01
