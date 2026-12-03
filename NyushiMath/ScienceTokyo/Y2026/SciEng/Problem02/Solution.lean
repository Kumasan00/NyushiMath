module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem02

/-- (2) の点全体：x, y, z はすべて正の整数で，x + y + z < n をみたす空間の点 (x, y, z)。 -/
def pointsLt (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 < n}

/-- (3) の点全体：x, y, z はすべて正の整数で，x + y + z = 3n かつ x < y < z をみたす
空間の点 (x, y, z)。 -/
def pointsEq (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 + p.2.1 + p.2.2 = 3 * n ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2}

/-- (1) 1 ≤ r < n のとき ₙCᵣ = ₙ₋₁Cᵣ + ₙ₋₁Cᵣ₋₁ かつ ₙ₊₁Cᵣ₊₁ = Σ_{k=r}^{n} ₖCᵣ。 -/
theorem part1 (n : ℕ) (_hn : 4 ≤ n) (r : ℕ) (hr₁ : 1 ≤ r) (hr₂ : r < n) :
    n.choose r = (n - 1).choose r + (n - 1).choose (r - 1) ∧
      (n + 1).choose (r + 1) = ∑ k ∈ Finset.Icc r n, k.choose r := by
  sorry

/-- (2) x + y + z < n をみたす点の個数は (n - 1)(n - 2)(n - 3)/6。 -/
theorem part2 (n : ℕ) (hn : 4 ≤ n) :
    ((pointsLt n).ncard : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) * ((n : ℚ) - 3) / 6 := by
  sorry

/-- (3) x + y + z = 3n かつ x < y < z をみたす点の個数は，n が偶数のとき (3n² - 6n + 4)/4，
n が奇数のとき (3n² - 6n + 3)/4。 -/
theorem part3 (n : ℕ) (hn : 4 ≤ n) :
    (Even n → ((pointsEq n).ncard : ℚ) = (3 * (n : ℚ) ^ 2 - 6 * n + 4) / 4) ∧
      (Odd n → ((pointsEq n).ncard : ℚ) = (3 * (n : ℚ) ^ 2 - 6 * n + 3) / 4) := by
  sorry

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem02
