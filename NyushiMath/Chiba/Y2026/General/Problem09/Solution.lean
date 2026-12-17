module

public import Mathlib

/-!
# 千葉大学 2026年度入試 文理共通 第9問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/General/Problem09/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.General.Problem09

/-- (1) p が素数のとき，0 以上の整数 n に対して nᵖ - n は p の倍数。 -/
theorem part1 (p : ℕ) (hp : p.Prime) (n : ℕ) : (p : ℤ) ∣ (n : ℤ) ^ p - n := by
  sorry

/-- (2) p が素数のとき，k = 0, 1, …, p - 1 のうち (kp + 1)ᵖ - (kp + 1) が p² の倍数となるものの
個数は 1。 -/
theorem part2 (p : ℕ) (hp : p.Prime) :
    {k : ℕ | k < p ∧ (p : ℤ) ^ 2 ∣ ((k : ℤ) * p + 1) ^ p - ((k : ℤ) * p + 1)}.ncard = 1 := by
  sorry

/-- (3) p が素数のとき，m = 0, 1, …, p² - 1 のうち mᵖ - m が p² の倍数となるものの個数は p。 -/
theorem part3 (p : ℕ) (hp : p.Prime) :
    {m : ℕ | m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ (m : ℤ) ^ p - m}.ncard = p := by
  sorry

end NyushiMath.Chiba.Y2026.General.Problem09
