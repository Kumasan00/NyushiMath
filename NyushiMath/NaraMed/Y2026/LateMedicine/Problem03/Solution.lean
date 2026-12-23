module

public import Mathlib

/-!
# 奈良県立医科大学 2026年度入試 後期 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2026/LateMedicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2026.LateMedicine.Problem03

/-- 双曲線 C: x² - y² = a²。 -/
def C (a : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 - p.2 ^ 2 = a ^ 2}

/-- (1) の図形 ℓ: x = α|y| + β。 -/
def ℓ (α β : ℝ) : Set (ℝ × ℝ) := {p | p.1 = α * |p.2| + β}

/-- (2) の C'：C の a ≦ x ≦ b の部分。 -/
def C' (a b : ℝ) : Set (ℝ × ℝ) := {p | p ∈ C a ∧ p.1 ∈ Set.Icc a b}

/-- (2) の S：|t| < log_c b を満たす t についての
点 (a(c^t + c^(-t))/2, a(c^t - c^(-t))/2) 全体の集合。 -/
noncomputable def S (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, |t| < Real.logb c b ∧
    p = (a * (c ^ t + c ^ (-t)) / 2, a * (c ^ t - c ^ (-t)) / 2)}

/-- (1) a = 1，α > 0 のとき，ℓ と C が 4 個の共有点を持つための必要十分条件は，
0 < α < 1 かつ √(1 - α²) < β < 1，または α > 1 かつ β < -1。 -/
theorem part1 {α β : ℝ} (hα : 0 < α) :
    (ℓ α β ∩ C 1).encard = 4 ↔
      (0 < α ∧ α < 1 ∧ √(1 - α ^ 2) < β ∧ β < 1) ∨ (1 < α ∧ β < -1) := by
  sorry

/-- (2) b > a ≧ 2，c > 1 のとき，C' は S の部分集合である。 -/
theorem part2 {a b c : ℝ} (ha : 2 ≤ a) (hab : a < b) (hc : 1 < c) : C' a b ⊆ S a b c := by
  sorry

end NyushiMath.NaraMed.Y2026.LateMedicine.Problem03
