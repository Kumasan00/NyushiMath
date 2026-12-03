module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 医学科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/MedDent/Problem02/README.md)

項数 n の数列 a_1, a_2, …, a_n を `a : Fin n → ℕ` で表す。`a i` は第 i + 1 項。
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.MedDent.Problem02

/-- (C1) 各項は 1 以上 6 以下の自然数である。 -/
def C1 {n : ℕ} (a : Fin n → ℕ) : Prop := ∀ i, 1 ≤ a i ∧ a i ≤ 6

/-- (C2) どの 2 項の和も 7 にならない（異なる 2 項 a_i, a_j（i ≠ j）の和）。 -/
def C2 {n : ℕ} (a : Fin n → ℕ) : Prop := ∀ i j, i ≠ j → a i + a j ≠ 7

/-- (C3) 各項の値のうち，異なるものがちょうど 2 種類である。 -/
def C3 {n : ℕ} (a : Fin n → ℕ) : Prop := (Set.range a).ncard = 2

/-- 項数 n の数列のうち (C1)，(C2) を満たすものの総数 p_n。 -/
noncomputable def p (n : ℕ) : ℕ := {a : Fin n → ℕ | C1 a ∧ C2 a}.ncard

/-- 項数 n の数列のうち (C1)，(C2)，(C3) を満たすものの総数 q_n。 -/
noncomputable def q (n : ℕ) : ℕ := {a : Fin n → ℕ | C1 a ∧ C2 a ∧ C3 a}.ncard

/-- (1) p_2 = 30，p_3 = 126。 -/
theorem part1 : p 2 = 30 ∧ p 3 = 126 := by
  sorry

/-- (2) q_n = 12(2^n - 2)。 -/
theorem part2 (n : ℕ) (hn : 2 ≤ n) : (q n : ℤ) = 12 * (2 ^ n - 2) := by
  sorry

/-- (3) p_n = 8・3^n - 12・2^n + 6。 -/
theorem part3 (n : ℕ) (hn : 2 ≤ n) : (p n : ℤ) = 8 * 3 ^ n - 12 * 2 ^ n + 6 := by
  sorry

end NyushiMath.ScienceTokyo.Y2026.MedDent.Problem02
