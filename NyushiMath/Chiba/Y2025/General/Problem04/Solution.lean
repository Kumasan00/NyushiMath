module

public import Mathlib
import NyushiMath.Lib.MeanInequality

/-!
# 千葉大学 2025年度入試 文理共通 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/General/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.General.Problem04

/-- 数列 {aₙ} の条件：a₁ = 10，a_{n+1} = (2/3)aₙ + 9/aₙ² (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 10 ∧ ∀ n ≥ 1, a (n + 1) = 2 / 3 * a n + 9 / a n ^ 2

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  refine ⟨fun n ↦ Nat.rec (motive := fun _ ↦ ℝ) 10 (fun _ x ↦ 2 / 3 * x + 9 / x ^ 2) (n - 1),
    rfl, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- aₙ ≠ 0 のとき，a_{n+1} - 3 = (aₙ - 3)²(2aₙ + 3)/(3aₙ²)。 -/
theorem succ_sub_three {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) (h : a n ≠ 0) :
    a (n + 1) - 3 = (a n - 3) ^ 2 * (2 * a n + 3) / (3 * a n ^ 2) := by
  rw [ha.2 n hn]
  field_simp
  ring

/-- (1) すべての自然数 n に対して aₙ > 3。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 1, 3 < a n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [ha.1]; norm_num
  | succ k hk ih =>
    have h := succ_sub_three ha hk (by linarith)
    have : 0 < (a k - 3) ^ 2 * (2 * a k + 3) / (3 * a k ^ 2) := by
      have : 0 < a k - 3 := by linarith
      positivity
    linarith

/-- aₙ ≠ 0 のとき，aₙ - a_{n+1} = (aₙ³ - 27)/(3aₙ²)。 -/
theorem sub_succ {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) (h : a n ≠ 0) :
    a n - a (n + 1) = (a n ^ 3 - 27) / (3 * a n ^ 2) := by
  rw [ha.2 n hn]
  field_simp
  ring

/-- (2) すべての自然数 n に対して a_{n+1} < aₙ。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 1, a (n + 1) < a n := by
  intro n hn
  have h3 := part1 ha n hn
  have h := sub_succ ha hn (by linarith)
  have : 0 < (a n ^ 3 - 27) / (3 * a n ^ 2) := by
    apply div_pos _ (by positivity)
    nlinarith [mul_pos (by linarith : (0 : ℝ) < a n - 3)
      (by positivity : 0 < a n ^ 2 + 3 * a n + 9)]
  linarith

/-- a_{n+1} - 3 = (2/3)(aₙ - 3) + (9/aₙ² - 1) で，aₙ > 3 より 9/aₙ² - 1 < 0 だから，
a_{n+1} - 3 < (2/3)(aₙ - 3)。 -/
theorem succ_sub_three_lt {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) - 3 < 2 / 3 * (a n - 3) := by
  have h3 := part1 ha n hn
  have h : a (n + 1) - 3 = 2 / 3 * (a n - 3) + (9 / a n ^ 2 - 1) := by
    rw [ha.2 n hn]
    ring
  have : 9 / a n ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  linarith

/-- 2 以上の n に対して aₙ - 3 < (2/3)^(n-1)(a₁ - 3)。 -/
theorem sub_three_lt {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 2 ≤ n) :
    a n - 3 < (2 / 3 : ℝ) ^ (n - 1) * (a 1 - 3) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using succ_sub_three_lt ha le_rfl
  | succ k hk ih =>
    have h := succ_sub_three_lt ha (by omega : 1 ≤ k)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ]
    nlinarith

/-- (3) 2 以上のすべての自然数 n に対して aₙ - 3 < 7 · (2/3)^(n-1)。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 2, a n - 3 < 7 * (2 / 3 : ℝ) ^ (n - 1) := by
  intro n hn
  have h := sub_three_lt ha hn
  rw [ha.1] at h
  linarith

namespace Alt.AMGM

open Finset

/-- x > 3 ならば，相加平均と相乗平均の関係より (2/3)x + 9/x² = x/3 + x/3 + 9/x² > 3·∛(x/3 · x/3 · 9/x²)
= 3（等号は x/3 = 9/x²，すなわち x = 3 のときに限る）。 -/
theorem three_lt_add (x : ℝ) (hx : 3 < x) : 3 < 2 / 3 * x + 9 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  -- x > 3 なので x/3 ≠ 9/x²
  have hne : x / 3 ≠ 9 / x ^ 2 := by
    intro h
    field_simp at h
    nlinarith [mul_pos (by linarith : (0 : ℝ) < x - 3) (by positivity : 0 < x ^ 2 + 3 * x + 9)]
  have h := (NyushiMath.prod_lt_sum_div_card_pow_iff (s := univ) (x := ![x / 3, x / 3, 9 / x ^ 2])
    univ_nonempty (fun i _ ↦ by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> positivity)).2
    ⟨0, mem_univ _, 2, mem_univ _, by simpa using hne⟩
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, card_univ, Fintype.card_fin] at h
  -- x/3 · x/3 · 9/x² = 1 だから，相加平均 (x/3 + x/3 + 9/x²)/3 は 1 より大きい
  rw [show x / 3 * (x / 3) * (9 / x ^ 2) = 1 by field_simp; ring] at h
  have h1 : 1 < (x / 3 + x / 3 + 9 / x ^ 2) / 3 := by
    by_contra hc
    push Not at hc
    linarith [pow_le_one₀ (n := 3) (by positivity) hc]
  linarith

/-- (1) 別解（相加平均と相乗平均の関係）：すべての自然数 n に対して aₙ > 3。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 1, 3 < a n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [ha.1]; norm_num
  | succ k hk ih =>
    rw [ha.2 k hk]
    exact three_lt_add (a k) ih

end Alt.AMGM

end NyushiMath.Chiba.Y2025.General.Problem04
