module

public import Mathlib

/-!
# 北海道大学 2025年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.LateScience.Problem01

/-- 関数 f(x) = (5/2)x(1 - x)。 -/
noncomputable def f (x : ℝ) : ℝ := 5 / 2 * x * (1 - x)

/-- 数列 {aₙ} の定義：a₁ = α，a_{n+1} = f(aₙ) (n = 1, 2, 3, …)。 -/
def Seq (α : ℝ) (a : ℕ → ℝ) : Prop :=
  a 1 = α ∧ ∀ n : ℕ, 1 ≤ n → a (n + 1) = f (a n)

/-- 条件を満たす数列が存在する：aₙ = f^{n-1}(α) は条件を満たす。 -/
theorem exists_seq (α : ℝ) : ∃ a, Seq α a := by
  refine ⟨fun n ↦ f^[n - 1] α, rfl, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Function.iterate_succ_apply']

/-- (1) 方程式 f(x) = 3/5 の解は x = 2/5，3/5。 -/
theorem part1 : {x : ℝ | f x = 3 / 5} = {2 / 5, 3 / 5} := by
  sorry

/-- (2) すべての実数 x について |f(x) - 3/5| ≤ (5/2)(|x - 3/5| + 1/5)|x - 3/5|。 -/
theorem part2 (x : ℝ) :
    |f x - 3 / 5| ≤ 5 / 2 * (|x - 3 / 5| + 1 / 5) * |x - 3 / 5| := by
  sorry

/-- (3) |α - 3/5| ≤ 1/16 のとき，すべての自然数 n について |aₙ - 3/5| ≤ (1/12)(3/4)ⁿ。 -/
theorem part3 {α : ℝ} (hα : |α - 3 / 5| ≤ 1 / 16) {a : ℕ → ℝ} (ha : Seq α a) {n : ℕ}
    (hn : 1 ≤ n) : |a n - 3 / 5| ≤ 1 / 12 * (3 / 4) ^ n := by
  sorry

end NyushiMath.Hokkaido.Y2025.LateScience.Problem01
