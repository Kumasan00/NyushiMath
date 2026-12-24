module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 経済学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Economics/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Economics.Problem02

open scoped Nat

/-- Tₙ = Σ_{k=1}^{n} (2/3ᵏ) · (k + 2)!/(k - 1)! · aₖ。 -/
noncomputable def T (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, 2 / 3 ^ k * (((k + 2)! : ℝ) / ((k - 1)! : ℝ)) * a k

/-- 数列 {aₙ} の条件：Tₙ = (n - 1/2)² (n = 1, 2, 3, …)。 -/
def IsSeq (a : ℕ → ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → T a n = ((n : ℝ) - 1 / 2) ^ 2

/-- 条件を満たす数列が存在する：a₁ = 1/16，aₙ = 3ⁿ (n - 1)/(n(n + 1)(n + 2)) (n ≧ 2)。 -/
theorem exists_isSeq : ∃ a, IsSeq a := by
  refine ⟨fun n ↦ if n = 1 then 1 / 16 else 3 ^ n * (((n : ℝ) - 1) / (n * (n + 1) * (n + 2))),
    fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => norm_num [T, Nat.factorial]
  | succ n hn ih =>
    have hn₀ : (n : ℝ) ≠ 0 := by positivity
    have hf : (n ! : ℝ) ≠ 0 := by positivity
    rw [T, Finset.sum_Icc_succ_top (by omega), ← T, ih, ite_eq_right (by omega), Nat.add_sub_cancel]
    simp only [show n + 1 + 2 = n + 2 + 1 by ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- (3) Sₙ = Σ_{k=1}^{n} aₖ。 -/
def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, a k

/-- (1) (23)～(25) a₁ = 1/16，(26)(27) a₂ = 3/8。 -/
theorem part1 {a : ℕ → ℝ} (ha : IsSeq a) : a 1 = 1 / 16 ∧ a 2 = 3 / 8 := by
  sorry

/-- (2) n ≧ 2 に対して，(28)(29) Tₙ - Tₙ₋₁ = 2n - 2，
(30)～(34) aₙ = 3ⁿ (n - 1)/(n(n + 1)(n + 2))（r = 3，s = 0，t = 1，u = 2）。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 2 ≤ n) :
    T a n - T a (n - 1) = 2 * n - 2 ∧
      a n = 3 ^ n * (((n : ℝ) - 1) / (n * (n + 1) * (n + 2))) := by
  sorry

/-- (3) (35)～(37) k ≧ 2 に対して aₖ = (1/2){3ᵏ⁺¹/((k + 1)(k + 2)) - 3ᵏ/((k + 1)k)}，
(38)～(44) n ≧ 1 に対して Sₙ = -11/16 + 3ⁿ⁺¹/(2(n + 1)(n + 2))（p = 1，q = 2）。 -/
theorem part3 {a : ℕ → ℝ} (ha : IsSeq a) :
    (∀ k : ℕ, 2 ≤ k →
      a k = 1 / 2 * (3 ^ (k + 1) / (((k : ℝ) + 1) * (k + 2)) - 3 ^ k / (((k : ℝ) + 1) * k))) ∧
    ∀ n : ℕ, 1 ≤ n → S a n = -11 / 16 + 3 ^ (n + 1) / (2 * ((n : ℝ) + 1) * (n + 2)) := by
  sorry

end NyushiMath.Keio.Y2025.Economics.Problem02
