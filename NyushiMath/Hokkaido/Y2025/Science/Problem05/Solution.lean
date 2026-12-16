module

public import Mathlib

/-!
# 北海道大学 2025年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem05

/-- (1) の選び方全体：k < a < b < c ≤ k + n を満たす整数 a, b, c の組 (a, b, c)。 -/
def choices (n : ℕ) (k : ℤ) : Set (ℤ × ℤ × ℤ) :=
  {(a, b, c) : ℤ × ℤ × ℤ | k < a ∧ a < b ∧ b < c ∧ c ≤ k + n}

/-- (2) の条件：整数 a, b, c は 1 ≤ a < b < c ≤ 2n を満たす。 -/
def Admissible (n : ℕ) (a b c : ℤ) : Prop := 1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 2 * n

/-- (2) の L：Admissible n a b c かつ a + b > c となる (a, b, c) の選び方の総数。 -/
noncomputable def L (n : ℕ) : ℕ :=
  {(a, b, c) : ℤ × ℤ × ℤ | Admissible n a b c ∧ a + b > c}.ncard

/-- (1) k < a < b < c ≤ k + n を満たす整数 a, b, c の選び方の総数は n(n - 1)(n - 2)/6。 -/
theorem part1 (n : ℕ) (hn : 3 ≤ n) (k : ℤ) :
    ((choices n k).ncard : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  sorry

/-- (2) L > ₙC₃。 -/
theorem part2 (n : ℕ) (hn : 3 ≤ n) : L n > Nat.choose n 3 := by
  sorry

end NyushiMath.Hokkaido.Y2025.Science.Problem05
