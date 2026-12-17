module

public import Mathlib
import NyushiMath.Lib.Sum

/-!
# 北海道大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Humanities.Problem03

/-- 数列 {aₙ} の定義：a₁ = 1，a₂ = 3，
(n + 1)a_{n+2} - (2n + 3)a_{n+1} + (n + 2)aₙ = 0 (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ a 2 = 3 ∧
    ∀ n : ℕ, 1 ≤ n → ((n : ℝ) + 1) * a (n + 2) - (2 * n + 3) * a (n + 1) + (n + 2) * a n = 0

/-- 条件を満たす数列が存在する：aₙ = n(n + 1)/2 は条件を満たす。 -/
theorem exists_seq : ∃ a, Seq a := by
  refine ⟨fun n ↦ (n : ℝ) * (n + 1) / 2, by norm_num, by norm_num, fun n _ ↦ ?_⟩
  push_cast
  ring

/-- (1) の bₙ = a_{n+1} - aₙ (n = 1, 2, 3, …)。 -/
def b (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n + 1) - a n

/-- (1) 漸化式は (n + 1)(a_{n+2} - a_{n+1}) = (n + 2)(a_{n+1} - aₙ)，すなわち
(n + 1)b_{n+1} = (n + 2)bₙ と書ける。 -/
theorem mul_b_succ {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * b a (n + 1) = ((n : ℝ) + 2) * b a n := by
  have h := ha.2.2 n hn
  simp only [b, add_assoc, one_add_one_eq_two]
  linear_combination h

/-- (1) b_{n+1} = (n + 2)/(n + 1) · bₙ (n = 1, 2, 3, …)。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a (n + 1) = ((n : ℝ) + 2) / (n + 1) * b a n := by
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linear_combination mul_b_succ ha hn

/-- (2) b₁ = a₂ - a₁ = 2。 -/
theorem b_one {a : ℕ → ℝ} (ha : Seq a) : b a 1 = 2 := by
  change a 2 - a 1 = 2
  rw [ha.1, ha.2.1]
  norm_num

/-- (2) b_{n+1}/(n + 2) = bₙ/(n + 1) より，bₙ/(n + 1) は定数列で，b₁/2 = 1 に等しい。 -/
theorem b_div_eq_one {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a n / ((n : ℝ) + 1) = 1 := by
  induction n, hn using Nat.le_induction with
  | base => rw [b_one ha]; norm_num
  | succ n hn ih =>
    have h : b a (n + 1) / ((n : ℝ) + 1 + 1) = b a n / ((n : ℝ) + 1) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linear_combination mul_b_succ ha hn
    rw [Nat.cast_succ, h, ih]

/-- (2) bₙ = n + 1 (n = 1, 2, 3, …)。 -/
theorem b_eq {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) : b a n = n + 1 :=
  (div_eq_one_iff_eq (by positivity)).1 (b_div_eq_one ha hn)

/-- (2) {bₙ} は {aₙ} の階差数列だから，a_{m+1} = a₁ + ∑_{k=1}^{m} b_k。 -/
theorem a_eq_add_sum (a : ℕ → ℝ) (m : ℕ) :
    a (m + 1) = a 1 + ∑ k ∈ Finset.Icc 1 m, b a k := by
  simp only [b]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_sub a (by omega)]
  ring

/-- (2) aₙ = n(n + 1)/2 (n = 1, 2, 3, …)。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (n : ℝ) * (n + 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_add_sum a m, Finset.sum_congr rfl fun k hk ↦ b_eq ha (Finset.mem_Icc.1 hk).1,
    Finset.sum_add_distrib, NyushiMath.sum_Icc_id, ha.1, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast
  ring

/-- (3) 1/aₙ = 2(1/n - 1/(n + 1)) (n = 1, 2, 3, …)。 -/
theorem one_div_a {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    1 / a n = 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [part2 ha hn]
  field_simp
  ring

/-- (3) 和の途中が相殺されて，∑_{n=1}^{N} (1/n - 1/(n + 1)) = 1 - 1/(N + 1)。 -/
theorem sum_telescope (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = 1 - 1 / ((N : ℝ) + 1) := by
  have h := Finset.sum_Ico_sub (M := ℝ) (fun i ↦ -(1 / (i : ℝ))) (by omega : 1 ≤ N + 1)
  push_cast at h
  have e (n : ℕ) : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) - -(1 / (n : ℝ)) := by
    ring
  simp_rw [e, ← Finset.Ico_add_one_right_eq_Icc, h]
  ring

/-- (3) ∑_{n=1}^{225} 1/aₙ = 225/113。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) :
    ∑ n ∈ Finset.Icc 1 225, 1 / a n = 225 / 113 := by
  rw [Finset.sum_congr rfl fun n hn ↦ one_div_a ha (Finset.mem_Icc.1 hn).1, ← Finset.mul_sum,
    sum_telescope]
  norm_num

namespace Alt.Induction

/-- (2) 別解（数学的帰納法）で使う：aₙ = n(n + 1)/2，a_{n+1} = (n + 1)(n + 2)/2 ならば，
漸化式より a_{n+2} = (n + 2)(n + 3)/2。 -/
theorem a_add_two {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n)
    (h₀ : a n = (n : ℝ) * (n + 1) / 2) (h₁ : a (n + 1) = ((n : ℝ) + 1) * (n + 2) / 2) :
    a (n + 2) = ((n : ℝ) + 2) * (n + 3) / 2 := by
  have h := ha.2.2 n hn
  rw [h₀, h₁] at h
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  linear_combination h

/-- (2) 別解（数学的帰納法）：aₙ = n(n + 1)/2 (n = 1, 2, 3, …)。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (n : ℝ) * (n + 1) / 2 := by
  -- aₙ，a_{n+1} の2項がともに式に合うことを n についての帰納法で示す
  have key : ∀ n, 1 ≤ n →
      a n = (n : ℝ) * (n + 1) / 2 ∧ a (n + 1) = ((n : ℝ) + 1) * (n + 2) / 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨by rw [ha.1]; norm_num, ?_⟩
      change a 2 = _
      rw [ha.2.1]
      norm_num
    | succ n hn ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, a_add_two ha hn ih.1 ih.2]
      push_cast
      ring
  exact (key n hn).1

end Alt.Induction

namespace Alt.Product

/-- (2) 別解（積の形）で使う：(1) をくり返し用いて，
b_{m+1} = (m + 2)/(m + 1) · (m + 1)/m ⋯ 3/2 · b₁ = ∏_{k=1}^{m} (k + 2)/(k + 1) · b₁。 -/
theorem b_succ_eq_prod {a : ℕ → ℝ} (ha : Seq a) (m : ℕ) :
    b a (m + 1) = (∏ k ∈ Finset.Icc 1 m, ((k : ℝ) + 2) / (k + 1)) * b a 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [part1 ha (Nat.le_add_left 1 m), ih, Finset.prod_Icc_succ_top (by omega)]
    push_cast
    ring

/-- (2) 別解（積の形）で使う：約分により ∏_{k=1}^{m} (k + 2)/(k + 1) = (m + 2)/2。 -/
theorem prod_eq (m : ℕ) : ∏ k ∈ Finset.Icc 1 m, ((k : ℝ) + 2) / (k + 1) = ((m : ℝ) + 2) / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

/-- (2) 別解（積の形）で使う：bₙ = n + 1 (n = 1, 2, 3, …)。 -/
theorem b_eq {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) : b a n = n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [b_succ_eq_prod ha, prod_eq, b_one ha]
  push_cast
  ring

/-- (2) 別解（積の形）：aₙ = n(n + 1)/2 (n = 1, 2, 3, …)。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = (n : ℝ) * (n + 1) / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [a_eq_add_sum a m, Finset.sum_congr rfl fun k hk ↦ b_eq ha (Finset.mem_Icc.1 hk).1,
    Finset.sum_add_distrib, NyushiMath.sum_Icc_id, ha.1, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul]
  push_cast
  ring

end Alt.Product

end NyushiMath.Hokkaido.Y2025.Humanities.Problem03
