module

public import Mathlib
public import NyushiMath.Nagoya.Y2026.Common.CoprimeTriples.Solution

/-!
# 名古屋大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Science/Problem03/README.md)

(1)(2) は文系 第2問 (1)(3) と共通。条件 (∗) と (1)(2) は `NyushiMath.Nagoya.Y2026.Common.CoprimeTriples` にある。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Science.Problem03

open scoped Nat
open NyushiMath.Nagoya.Y2026.Common.CoprimeTriples

/-- (1) 条件 (∗) かつ abc = 120，a ≤ b ≤ c をみたす組 (a, b, c) は
(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)。 -/
theorem part1 :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      {(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)} :=
  Common.CoprimeTriples.part1

/-- (2) N ≥ 2 のとき，条件 (∗) かつ abc = N! をみたす組 (a, b, c) の個数は 3^m
（m は N 以下の素数の個数）。 -/
theorem part2 (N : ℕ) (hN : 2 ≤ N) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ)}.ncard =
      3 ^ {p : ℕ | p.Prime ∧ p ≤ N}.ncard :=
  Common.CoprimeTriples.part2 N hN

/-- (3) N ≥ 2 のとき，条件 (∗) かつ abc = N!，a ≤ b ≤ c をみたす組 (a, b, c) の個数は
(3^m + 3)/6（m は N 以下の素数の個数）。 -/
theorem part3 (N : ℕ) (hN : 2 ≤ N) :
    ({t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ) ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2}.ncard : ℚ) =
      (3 ^ {p : ℕ | p.Prime ∧ p ≤ N}.ncard + 3) / 6 := by
  sorry

end NyushiMath.Nagoya.Y2026.Science.Problem03
