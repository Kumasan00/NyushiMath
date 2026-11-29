module

public import Mathlib

/-!
# 2026年度入試 理科 第6問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2026/Science/Problem06/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2026.Science.Problem06

/-- n の正の約数のうち 3 で割って 1 余るものの個数 f(n)。 -/
def f (n : ℕ) : ℕ := (n.divisors.filter (· % 3 = 1)).card

/-- n の正の約数のうち 3 で割って 2 余るものの個数 g(n)。 -/
def g (n : ℕ) : ℕ := (n.divisors.filter (· % 3 = 2)).card

/-- (1) f(2800) = 16, g(2800) = 14。 -/
theorem part1 : f 2800 = 16 ∧ g 2800 = 14 := by
  sorry

/-- (2) f(n) ≥ g(n)。 -/
theorem part2 (n : ℕ) (hn : 0 < n) : g n ≤ f n := by
  sorry

/-- (3) g(n) = 15 のとき f(n) のとりうる値は 15, 16, 18, 20, 30。 -/
theorem part3 (v : ℕ) :
    (∃ n, 0 < n ∧ g n = 15 ∧ f n = v) ↔ v ∈ ({15, 16, 18, 20, 30} : Set ℕ) := by
  sorry

end TodaiMath.Y2026.Science.Problem06
