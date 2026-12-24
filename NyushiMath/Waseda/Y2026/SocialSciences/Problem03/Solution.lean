module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 社会科学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SocialSciences/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SocialSciences.Problem03

/-- (1) 31x + 19y = 1 の整数解は，x = -19k + 8，y = 31k - 13（k は整数）。 -/
theorem part1 :
    {p : ℤ × ℤ | 31 * p.1 + 19 * p.2 = 1} = {p | ∃ k : ℤ, p = (-19 * k + 8, 31 * k - 13)} := by
  sorry

/-- (2) 19 で割ると割り切れ，31 で割ると 1 余る最小の自然数は 342。 -/
theorem part2 : IsLeast {n : ℕ | 0 < n ∧ 19 ∣ n ∧ n % 31 = 1} 342 := by
  sorry

/-- (3) 19 で割ると 10 余り，31 で割ると 20 余る最小の自然数は 485。 -/
theorem part3 : IsLeast {n : ℕ | 0 < n ∧ n % 19 = 10 ∧ n % 31 = 20} 485 := by
  sorry

end NyushiMath.Waseda.Y2026.SocialSciences.Problem03
