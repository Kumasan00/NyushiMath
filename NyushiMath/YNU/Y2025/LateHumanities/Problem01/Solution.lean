module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateHumanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateHumanities.Problem01

open Set

/-- (i) の関数 F₁(x) = (x - 1)³ - 4|x - 1/2|³。 -/
noncomputable def F₁ (x : ℝ) : ℝ := (x - 1) ^ 3 - 4 * |x - 1 / 2| ^ 3

/-- (ii) の関数 Fₙ(x) = (x - 1)³ - (n + 1)²|x - c|³（c に k_{n-1} を入れる）。 -/
noncomputable def F (n : ℕ) (c x : ℝ) : ℝ := (x - 1) ^ 3 - ((n : ℝ) + 1) ^ 2 * |x - c| ^ 3

/-- 数列 {kₙ} の条件：(i) F₁ は 0 ≤ x ≤ 1 において x = k₁ で最大値をとる，
(ii) n = 2, 3, 4, … に対して Fₙ は 0 ≤ x ≤ 1 において x = kₙ で最大値をとる。 -/
def IsSeq (k : ℕ → ℝ) : Prop :=
  (k 1 ∈ Icc 0 1 ∧ IsMaxOn F₁ (Icc 0 1) (k 1)) ∧
    ∀ n ≥ 2, k n ∈ Icc 0 1 ∧ IsMaxOn (F n (k (n - 1))) (Icc 0 1) (k n)

/-- 条件 (i)，(ii) を満たす数列 {kₙ} が存在する。 -/
theorem exists_isSeq : ∃ k, IsSeq k := by
  sorry

/-- (1) k₁ = 2/3。 -/
theorem part1 {k : ℕ → ℝ} (hk : IsSeq k) : k 1 = 2 / 3 := by
  sorry

/-- (2) n ≥ 1 に対して kₙ = (n + 1)/(n + 2)。 -/
theorem part2 {k : ℕ → ℝ} (hk : IsSeq k) {n : ℕ} (hn : 1 ≤ n) :
    k n = ((n : ℝ) + 1) / (n + 2) := by
  sorry

end NyushiMath.YNU.Y2025.LateHumanities.Problem01
