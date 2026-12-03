module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第5問 [I]

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem05I/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05I

/-- 正の整数 k を k 個ずつ，小さいものから順に並べた数列の第 n 項 a_n（n ≥ 1）。
k = 1, 2, …, n をそれぞれ k 個ずつ並べた部分の第 n 項として書く（各 k が1個以上あるので，
この部分は n 項以上あり，数列の第 n 項を含む）。 -/
def a (n : ℕ) : ℕ :=
  ((List.range' 1 n).flatMap fun k ↦ List.replicate k k).getD (n - 1) 0

/-- (1) a_2026 = 64。 -/
theorem part1 : a 2026 = 64 := by
  sorry

/-- (2) の対象：どのような n に対しても a_n = [√(2n) + p] が成り立つ。 -/
def Holds (p : ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = ⌊√(2 * n) + p⌋

/-- (2) どのような n に対しても a_n = [√(2n) + p] が成り立つ実数 p は 1/2。 -/
theorem part2 (p : ℝ) : Holds p ↔ p = 1 / 2 := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem05I
