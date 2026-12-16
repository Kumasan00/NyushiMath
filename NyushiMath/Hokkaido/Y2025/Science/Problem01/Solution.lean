module

public import Mathlib

/-!
# 北海道大学 2025年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Science.Problem01

/-- 数列 {aₙ} の条件：a₁ = α で公比が r の等比数列（a_{n+1} = r aₙ (n = 1, 2, 3, …)）。 -/
def IsGeom (α r : ℝ) (a : ℕ → ℝ) : Prop :=
  a 1 = α ∧ ∀ n : ℕ, 1 ≤ n → a (n + 1) = r * a n

/-- 条件を満たす数列が存在する：aₙ = α rⁿ⁻¹ は条件を満たす。 -/
theorem exists_isGeom (α r : ℝ) : ∃ a, IsGeom α r a := by
  refine ⟨fun n ↦ α * r ^ (n - 1), by simp, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  ring

/-- 数列 {bₙ}：bₙ = log_{aₙ}(a_{n+1}) (n = 1, 2, 3, …)。 -/
noncomputable def b (a : ℕ → ℝ) (n : ℕ) : ℝ := Real.logb (a n) (a (n + 1))

/-- (1) bₙ = (1 + n log_α r)/(1 + (n - 1) log_α r) (n = 1, 2, 3, …)。 -/
theorem part1 {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a)
    {n : ℕ} (hn : 1 ≤ n) :
    b a n = (1 + n * Real.logb α r) / (1 + ((n : ℝ) - 1) * Real.logb α r) := by
  sorry

/-- (2) すべての自然数 n について bₙ = (n + 2)/(n + 1) が成り立つための必要十分条件は r = √α。 -/
theorem part2 {α r : ℝ} (hα : 1 < α) (hr : 1 < r) {a : ℕ → ℝ} (ha : IsGeom α r a) :
    (∀ n : ℕ, 1 ≤ n → b a n = ((n : ℝ) + 2) / (n + 1)) ↔ r = √α := by
  sorry

/-- (3) (2) の答え r = √α を代入：積 a₁a₂，a₁a₂a₃，a₁a₂a₃a₄ の整数部分がそれぞれ 2 桁，3 桁，
4 桁になるような α の範囲は 10^(4/9) ≤ α < 10^(4/7)。 -/
theorem part3 {α : ℝ} (hα : 1 < α) {a : ℕ → ℝ} (ha : IsGeom α √α a) :
    ((Nat.digits 10 ⌊a 1 * a 2⌋₊).length = 2 ∧
        (Nat.digits 10 ⌊a 1 * a 2 * a 3⌋₊).length = 3 ∧
        (Nat.digits 10 ⌊a 1 * a 2 * a 3 * a 4⌋₊).length = 4) ↔
      α ∈ Set.Ico ((10 : ℝ) ^ ((4 : ℝ) / 9)) ((10 : ℝ) ^ ((4 : ℝ) / 7)) := by
  sorry

end NyushiMath.Hokkaido.Y2025.Science.Problem01
