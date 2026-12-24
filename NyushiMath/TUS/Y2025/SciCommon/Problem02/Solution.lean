module

public import Mathlib

/-!
# 東京理科大学 2025年度入試 理学部第一部 学部共通 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/TUS/Y2025/SciCommon/Problem02/README.md)

a_1, a_2, …, a_n を `a : Fin n → ℕ`，b_1, b_2, …, b_n を `b : Fin n → ℕ` で表す。
`a i`，`b i` は第 i + 1 項。
-/

@[expose] public section

namespace NyushiMath.TUS.Y2025.SciCommon.Problem02

/-- a_1, …, a_n は自然数 1, 2, …, 2n から異なる n 個を選んで並べたもの，b_1, …, b_n は
選ばれなかった n 個を（重複なく）並べたものである。 -/
def IsArrangement {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  (∀ i, a i ∈ Set.Icc 1 (2 * n)) ∧ a.Injective ∧
    b.Injective ∧ Set.range b = Set.Icc 1 (2 * n) \ Set.range a

/-- 和 ∑ a_i b_i。 -/
def S {n : ℕ} (a b : Fin n → ℕ) : ℝ := ∑ i, (a i : ℝ) * b i

/-- (2) の対象：a_i，b_i のあらゆる取り方にわたる ∑ a_i b_i の値の集合。 -/
def values (n : ℕ) : Set ℝ := {s | ∃ a b : Fin n → ℕ, IsArrangement a b ∧ S a b = s}

/-- (3) の対象：すべての a_i が奇数という条件のもとでの ∑ a_i b_i の値の集合。 -/
def oddValues (n : ℕ) : Set ℝ :=
  {s | ∃ a b : Fin n → ℕ, IsArrangement a b ∧ (∀ i, Odd (a i)) ∧ S a b = s}

/-- (3) の「最小値を与える a_i，b_i」：すべての a_i が奇数である取り方のうち，
∑ a_i b_i がその条件のもとでの最小値になるもの。 -/
def IsMinimizer {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  IsArrangement a b ∧ (∀ i, Odd (a i)) ∧ IsLeast (oddValues n) (S a b)

/-- (1) ∑ a_i b_i + (1/2) ∑ (a_i - b_i)² = n(2n + 1)(4n + 1)/6。 -/
theorem part1 {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℕ} (h : IsArrangement a b) :
    S a b + 1 / 2 * ∑ i, ((a i : ℝ) - b i) ^ 2 = n * (2 * n + 1) * (4 * n + 1) / 6 := by
  sorry

/-- (2) ∑ a_i b_i の最大値は n(n + 1)(4n - 1)/3。 -/
theorem part2 {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (values n) (n * (n + 1) * (4 * n - 1) / 3) := by
  sorry

/-- (3) すべての a_i が奇数という条件のもとで，∑ a_i b_i の最小値は n(n + 1)(2n + 1)/3 であり，
最小値を与える a_i，b_i に対し ∑ 1/(a_i(2n - 1 - b_i)) = -n/(2n - 1)。 -/
theorem part3 {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (oddValues n) (n * (n + 1) * (2 * n + 1) / 3) ∧
      ∀ a b : Fin n → ℕ, IsMinimizer a b →
        ∑ i, 1 / ((a i : ℝ) * (2 * n - 1 - b i)) = -n / (2 * n - 1) := by
  sorry

end NyushiMath.TUS.Y2025.SciCommon.Problem02
