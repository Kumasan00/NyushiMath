module

public import Mathlib

/-!
# 互いに素な3つ組（名古屋大学 2026年度入試 理系 第3問 (1)(2)・文系 第2問 (1)(3)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Common/CoprimeTriples/README.md)

理系 (1)(2) と文系 (1)(3) が共通。理系 (3) は `NyushiMath.Nagoya.Y2026.Science.Problem03`、
文系 (2) は `NyushiMath.Nagoya.Y2026.Humanities.Problem02` にある。
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Common.CoprimeTriples

open scoped Nat

/-- 条件 (∗)：a, b, c は 1 以上の整数であり，a と b，a と c，b と c の最大公約数はそれぞれ 1。 -/
def Cond (a b c : ℤ) : Prop :=
  1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ Int.gcd a b = 1 ∧ Int.gcd a c = 1 ∧ Int.gcd b c = 1

/-- (1) 条件 (∗) かつ abc = 120，a ≤ b ≤ c をみたす組 (a, b, c) は
(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)。 -/
theorem part1 :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = 120 ∧
        t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2} =
      {(1, 1, 120), (1, 3, 40), (1, 5, 24), (1, 8, 15), (3, 5, 8)} := by
  sorry

/-- (2) N ≥ 2 のとき，条件 (∗) かつ abc = N! をみたす組 (a, b, c) の個数は 3^m
（m は N 以下の素数の個数）。 -/
theorem part2 (N : ℕ) (hN : 2 ≤ N) :
    {t : ℤ × ℤ × ℤ | Cond t.1 t.2.1 t.2.2 ∧ t.1 * t.2.1 * t.2.2 = (N ! : ℤ)}.ncard =
      3 ^ {p : ℕ | p.Prime ∧ p ≤ N}.ncard := by
  sorry

end NyushiMath.Nagoya.Y2026.Common.CoprimeTriples
