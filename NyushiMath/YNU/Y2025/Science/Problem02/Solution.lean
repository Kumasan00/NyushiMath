module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/Science/Problem02/README.md)

さいころ 1 個を 3 回投げた結果は，出た目の組 (n₁, n₂, n₃) で表す。目の組は 6³ 通りあり，
どれも同様に確からしいので，確率は条件を満たす目の組の数を 6³ で割ったものとする。
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.Science.Problem02

open Real

/-- さいころ 1 個を 3 回投げたときの目の組 (n₁, n₂, n₃) の全体：n₁, n₂, n₃ はそれぞれ 1 以上
6 以下の整数。 -/
def outcomes : Finset (ℕ × ℕ × ℕ) :=
  Finset.Icc 1 6 ×ˢ Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

/-- 目の組 (n₁, n₂, n₃) が事象 E を満たす確率：6³ 通りの目の組のうち E を満たすものの割合。 -/
noncomputable def prob (E : ℕ × ℕ × ℕ → Prop) : ℚ :=
  {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) | E t}.ncard / 6 ^ 3

/-- 原点 O。 -/
def O : ℝ × ℝ := (0, 0)

/-- 目 n で定まる点 A(cos (2n/5)π, sin (2n/5)π)。 -/
noncomputable def A (n : ℕ) : ℝ × ℝ := (cos (2 * (n : ℝ) / 5 * π), sin (2 * (n : ℝ) / 5 * π))

/-- ベクトル a→，b→ が平行：a→ ≠ 0→，b→ ≠ 0→ で，a→ = k b→ となる実数 k がある。 -/
def IsParallel (a b : ℝ × ℝ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ ∃ k : ℝ, a = k • b

/-- 目の組 (n₁, n₂, n₃) で，OA₁→ + OA₂→ と OA₃→ が平行。 -/
def Parallel (t : ℕ × ℕ × ℕ) : Prop :=
  IsParallel ((A t.1 - O) + (A t.2.1 - O)) (A t.2.2 - O)

/-- (3) の対象：OA₁→ + OA₂→ と OA₃→ が平行になるという条件のもとで，n₁，n₂，n₃ がすべて奇数で
ある条件付き確率。 -/
noncomputable def condProb : ℚ :=
  prob (fun t ↦ Parallel t ∧ (Odd t.1 ∧ Odd t.2.1 ∧ Odd t.2.2)) / prob Parallel

/-- (1) 点 A₁，A₂，A₃ がすべて一致する確率は 1/18。 -/
theorem part1 : prob (fun (n₁, n₂, n₃) ↦ A n₁ = A n₂ ∧ A n₂ = A n₃) = 1 / 18 := by
  sorry

/-- (2) OA₁→ + OA₂→ と OA₃→ が平行になる確率は 11/54。 -/
theorem part2 : prob Parallel = 11 / 54 := by
  sorry

/-- (3) OA₁→ + OA₂→ と OA₃→ が平行になるという条件のもとで，n₁，n₂，n₃ がすべて奇数である
条件付き確率は 5/44。 -/
theorem part3 : condProb = 5 / 44 := by
  sorry

end NyushiMath.YNU.Y2025.Science.Problem02
