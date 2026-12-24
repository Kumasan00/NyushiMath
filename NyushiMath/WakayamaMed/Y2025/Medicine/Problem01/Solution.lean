module

public import Mathlib

/-!
# 和歌山県立医科大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2025/Medicine/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2025.Medicine.Problem01

/-- f(n)：自然数 n の正の約数の総和。 -/
def f (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- (1) f(10) = 18，f(20) = 42 である。 -/
theorem part1 : f 10 = 18 ∧ f 20 = 42 := by
  sorry

/-- (2) 自然数 k に対して f(2ᵏ) = 2ᵏ⁺¹ - 1 である。 -/
theorem part2 (k : ℕ) (hk : 0 < k) : (f (2 ^ k) : ℤ) = 2 ^ (k + 1) - 1 := by
  sorry

/-- (3) N = 2ᵏ・5 とするとき，f(N) が N の倍数となるような自然数 k は存在しない。 -/
theorem part3 : ¬ ∃ k N : ℕ, 0 < k ∧ N = 2 ^ k * 5 ∧ N ∣ f N := by
  sorry

/-- (4) N = 2ᵏ・21 とするとき，f(N) が N の倍数となるような自然数 k は存在し，そのような k と N の組は
(k, N) = (5, 672) だけである。 -/
theorem part4 :
    {(k, N) : ℕ × ℕ | 0 < k ∧ N = 2 ^ k * 21 ∧ N ∣ f N} = {(5, 672)} := by
  sorry

end NyushiMath.WakayamaMed.Y2025.Medicine.Problem01
