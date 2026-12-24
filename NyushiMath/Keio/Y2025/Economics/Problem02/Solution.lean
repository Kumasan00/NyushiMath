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

/-- n ≧ 1 のとき，(n + 2)!/(n - 1)! = n(n + 1)(n + 2)。 -/
theorem factorial_div {n : ℕ} (hn : 1 ≤ n) :
    ((n + 2)! : ℝ) / ((n - 1)! : ℝ) = n * (n + 1) * (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, div_eq_iff hm]
  simp only [show m + 1 + 2 = m + 2 + 1 by ring, Nat.factorial_succ]
  push_cast
  ring

/-- n ≧ 2 のとき，和の定義から Tₙ - Tₙ₋₁ = (2/3ⁿ) · n(n + 1)(n + 2) · aₙ。 -/
theorem T_sub_T_pred (a : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    T a n - T a (n - 1) = 2 / 3 ^ n * (n * (n + 1) * (n + 2)) * a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [Nat.add_sub_cancel, T, Finset.sum_Icc_succ_top (by omega), ← T, add_sub_cancel_left,
    factorial_div (by omega)]

/-- (1) (23)～(25) a₁ = 1/16，(26)(27) a₂ = 3/8。 -/
theorem part1 {a : ℕ → ℝ} (ha : IsSeq a) : a 1 = 1 / 16 ∧ a 2 = 3 / 8 := by
  have h₁ := ha 1 le_rfl
  have h₂ := ha 2 one_le_two
  rw [T, Finset.sum_Icc_succ_top (by omega)] at h₂
  simp only [T, Finset.Icc_self, Finset.sum_singleton] at h₁ h₂
  norm_num [Nat.factorial] at h₁ h₂
  constructor <;> linarith

/-- (2) n ≧ 2 に対して，(28)(29) Tₙ - Tₙ₋₁ = 2n - 2，
(30)～(34) aₙ = 3ⁿ (n - 1)/(n(n + 1)(n + 2))（r = 3，s = 0，t = 1，u = 2）。 -/
theorem part2 {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 2 ≤ n) :
    T a n - T a (n - 1) = 2 * n - 2 ∧
      a n = 3 ^ n * (((n : ℝ) - 1) / (n * (n + 1) * (n + 2))) := by
  have hT : T a n - T a (n - 1) = 2 * n - 2 := by
    rw [ha n (by omega), ha (n - 1) (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  refine ⟨hT, ?_⟩
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have h := T_sub_T_pred a hn
  rw [hT] at h
  field_simp at h ⊢
  linarith

/-- k ≧ 2 のとき，(k + 2) - 3k = -2(k - 1) による部分分数分解で
aₖ = (1/2){3ᵏ⁺¹/((k + 1)(k + 2)) - 3ᵏ/((k + 1)k)}。 -/
theorem a_eq_sub {a : ℕ → ℝ} (ha : IsSeq a) {k : ℕ} (hk : 2 ≤ k) :
    a k = 1 / 2 * (3 ^ (k + 1) / (((k : ℝ) + 1) * (k + 2)) - 3 ^ k / (((k : ℝ) + 1) * k)) := by
  have hk₀ : (k : ℝ) ≠ 0 := by positivity
  rw [(part2 ha hk).2]
  field_simp
  ring

/-- bₖ = 3ᵏ/((k + 1)k) とおくと，k ≧ 2 で aₖ = (bₖ₊₁ - bₖ)/2 だから，
n ≧ 1 のとき Σ_{k=2}^{n} aₖ = (bₙ₊₁ - b₂)/2。 -/
theorem sum_a_eq {a : ℕ → ℝ} (ha : IsSeq a) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 2 (n + 1), a k =
      1 / 2 * (3 ^ (n + 1) / (((n : ℝ) + 1) * (n + 2)) - 3 ^ 2 / ((2 + 1) * 2)) := by
  let b : ℕ → ℝ := fun k ↦ 3 ^ k / (((k : ℝ) + 1) * k)
  have h : ∀ k ∈ Finset.Ico 2 (n + 1), a k = 1 / 2 * (b (k + 1) - b k) := fun k hk ↦ by
    rw [a_eq_sub ha (Finset.mem_Ico.1 hk).1]
    simp only [b]
    push_cast
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, Finset.sum_Ico_sub b (by omega)]
  simp only [b]
  push_cast
  ring

/-- (3) (35)～(37) k ≧ 2 に対して aₖ = (1/2){3ᵏ⁺¹/((k + 1)(k + 2)) - 3ᵏ/((k + 1)k)}，
(38)～(44) n ≧ 1 に対して Sₙ = -11/16 + 3ⁿ⁺¹/(2(n + 1)(n + 2))（p = 1，q = 2）。 -/
theorem part3 {a : ℕ → ℝ} (ha : IsSeq a) :
    (∀ k : ℕ, 2 ≤ k →
      a k = 1 / 2 * (3 ^ (k + 1) / (((k : ℝ) + 1) * (k + 2)) - 3 ^ k / (((k : ℝ) + 1) * k))) ∧
    ∀ n : ℕ, 1 ≤ n → S a n = -11 / 16 + 3 ^ (n + 1) / (2 * ((n : ℝ) + 1) * (n + 2)) := by
  refine ⟨fun k hk ↦ a_eq_sub ha hk, fun n hn ↦ ?_⟩
  have hS : S a n = a 1 + ∑ k ∈ Finset.Ico 2 (n + 1), a k := by
    rw [S, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [hS, (part1 ha).1, sum_a_eq ha hn]
  field_simp
  ring

end NyushiMath.Keio.Y2025.Economics.Problem02
