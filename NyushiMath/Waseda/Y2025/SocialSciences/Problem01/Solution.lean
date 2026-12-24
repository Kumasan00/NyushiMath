module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 社会科学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SocialSciences/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SocialSciences.Problem01

/-- fₚ(n)：nᵖ の 1 の位の数（10 で割った余り）。 -/
def f (p n : ℕ) : ℕ := n ^ p % 10

/-- (1) f₂(n)（n は自然数）の取りうる値は 0，1，4，5，6，9。 -/
theorem part1 : f 2 '' Set.Ici 1 = {0, 1, 4, 5, 6, 9} := by
  sorry

/-- (2) 自然数 n に対して f₅(n) - f₁(n) = 0。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : (f 5 n : ℤ) - f 1 n = 0 := by
  sorry

/-- (3) f₁₀₀(n)（n は自然数）の取りうる値は 0，1，5，6。 -/
theorem part3 : f 100 '' Set.Ici 1 = {0, 1, 5, 6} := by
  sorry

end NyushiMath.Waseda.Y2025.SocialSciences.Problem01
