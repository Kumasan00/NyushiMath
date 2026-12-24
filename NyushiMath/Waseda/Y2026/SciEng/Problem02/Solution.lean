module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem02/README.md)

自然数は正の整数とし，`ℕ` の元で正のものとして表す。
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem02

/-- 自然数解全体：方程式 √(m - √n) + √(m + √n) - (1/k)√(mn) = 0 を満たす自然数の組 (m, n)。
左辺が意味をもつように，根号の中 m - √n が 0 以上であることも条件に入れる（Lean の √ は負の数で
0 になるため。ほかの根号の中は明らかに 0 以上）。 -/
def solutions (k : ℕ) : Set (ℕ × ℕ) :=
  {(m, n) | 0 < m ∧ 0 < n ∧ 0 ≤ (m : ℝ) - √n ∧
    √((m : ℝ) - √n) + √((m : ℝ) + √n) - 1 / (k : ℝ) * √((m : ℝ) * n) = 0}

/-- (1) 自然数解 (m, n) が存在するならば，2k² ≤ n < 4k²。 -/
theorem part1 {k m n : ℕ} (hk : 0 < k) (h : (m, n) ∈ solutions k) :
    2 * k ^ 2 ≤ n ∧ n < 4 * k ^ 2 := by
  sorry

/-- (2) それぞれの k に対して，自然数解は少なくとも 1 つ存在し，その個数は有限で √2 k より小さい。 -/
theorem part2 {k : ℕ} (hk : 0 < k) :
    (solutions k).Nonempty ∧ (solutions k).Finite ∧ ((solutions k).ncard : ℝ) < √2 * k := by
  sorry

/-- (3) k = 3 のとき，自然数解は (m, n) = (6, 27)，(9, 32)，(18, 35)。 -/
theorem part3 : solutions 3 = {(6, 27), (9, 32), (18, 35)} := by
  sorry

end NyushiMath.Waseda.Y2026.SciEng.Problem02
