module

public import Mathlib

/-!
# 京都大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Science.Problem03

open Polynomial

/-- 整数係数の多項式 (x + 1)^(2^(n+1)) - (x² + 1)^(2^n)。 -/
noncomputable def poly (n : ℕ) : ℤ[X] := (X + 1) ^ 2 ^ (n + 1) - (X ^ 2 + 1) ^ 2 ^ n

/-- 条件：多項式のすべての係数が 2^m で割り切れる。 -/
def AllCoeffsDvd (n m : ℕ) : Prop := ∀ k, (2 : ℤ) ^ m ∣ (poly n).coeff k

/-- n が正の整数のとき，すべての係数が 2^m で割り切れるような正の整数 m の最大値は n + 1 である。 -/
theorem main (n : ℕ) (hn : 0 < n) :
    IsGreatest {m : ℕ | 0 < m ∧ AllCoeffsDvd n m} (n + 1) := by
  sorry

end NyushiMath.Kyoto.Y2026.Science.Problem03
