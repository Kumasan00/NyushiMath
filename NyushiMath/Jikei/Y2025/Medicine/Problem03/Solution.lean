module

public import Mathlib

/-!
# 東京慈恵会医科大学 2025年度入試 医学科 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2025/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2025.Medicine.Problem03

/-- 不等式 x² - py² ≧ -1 の表す領域 D。 -/
def D (p : ℕ) : Set (ℝ × ℝ) := {q | q.1 ^ 2 - p * q.2 ^ 2 ≥ -1}

/-- 円 (x - p)² + y² = r。 -/
def circle (p r : ℕ) : Set (ℝ × ℝ) := {q | (q.1 - p) ^ 2 + q.2 ^ 2 = r}

/-- (2) の関係式 (x - p)² + y² = r（(1) の答え r = p - 1 を代入）をみたす互いに異なる素数の組
(x, y, p) の全体。 -/
def primeTriples : Set (ℕ × ℕ × ℕ) :=
  {(x, y, p) | x.Prime ∧ y.Prime ∧ p.Prime ∧ x ≠ y ∧ y ≠ p ∧ x ≠ p ∧
    ((x : ℤ) - p) ^ 2 + (y : ℤ) ^ 2 = p - 1}

/-- (2) の対象：関係式をみたす互いに異なる素数の組 (x, y, p) のうち，p の値が最小となるもの。 -/
def minTriples : Set (ℕ × ℕ × ℕ) :=
  {t | t ∈ primeTriples ∧ ∀ s ∈ primeTriples, t.2.2 ≤ s.2.2}

/-- (1) 円 (x - p)² + y² = r が領域 D に含まれるような最大の自然数 r は p - 1 である。 -/
theorem part1 (p : ℕ) (hp : 2 ≤ p) :
    IsGreatest {r : ℕ | 1 ≤ r ∧ circle p r ⊆ D p} (p - 1) := by
  sorry

/-- (2) p の値が最小となる組は (x, y, p) = (47, 2, 41) だけである。 -/
theorem part2 : minTriples = {(47, 2, 41)} := by
  sorry

end NyushiMath.Jikei.Y2025.Medicine.Problem03
