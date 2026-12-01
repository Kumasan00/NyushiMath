module

public import Mathlib

/-!
# 京都大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyoto/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyoto.Y2026.Humanities.Problem03

/-- N は 0 以上の整数 m と 0 以上の整数 k を用いて N = 3m + pk と表すことができる。 -/
def Representable (p N : ℕ) : Prop := ∃ m k : ℕ, N = 3 * m + p * k

/-- (1) p が 3 より大きい素数のとき，2p 以上の整数 N は N = 3m + pk（m, k は 0 以上の整数）と
表すことができる。 -/
theorem part1 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (N : ℕ) (hN : 2 * p ≤ N) :
    Representable p N := by
  sorry

/-- (2) N = 3m + pk（m, k は 0 以上の整数）と表すことができない 0 以上の整数 N の個数は p - 1。 -/
theorem part2 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    {N : ℕ | ¬ Representable p N}.ncard = p - 1 := by
  sorry

end NyushiMath.Kyoto.Y2026.Humanities.Problem03
