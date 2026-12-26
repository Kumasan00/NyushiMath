module

public import Mathlib
public import NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence.Solution
import NyushiMath.Lib.Recurrence

/-!
# 北海道大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Science/Problem01/README.md)

(2) の漸化式の変形が文系 第2問 (1) と共通。初項は理系では -8，文系では 4 で，文系ではすべての項が正とされている。
設定と共通部分の証明は `NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Science.Problem01

open NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence

/-- 数列 {aₙ} の条件：a₁ = -8，a_{n+1}(aₙ + 1) = 2 (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop := a 1 = -8 ∧ Rec a

/-- (3) の一般項の分母は 0 にならない：2ⁿ + 3(-1)ⁿ ≠ 0（n 奇数のとき 2ⁿ ≠ 3）。 -/
theorem two_pow_add_ne_zero (n : ℕ) : (2 : ℝ) ^ n + 3 * (-1) ^ n ≠ 0 := by
  rcases neg_one_pow_eq_or ℝ n with h | h
  · rw [h]
    positivity
  · rw [h]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> norm_num at *
    · have : (4 : ℝ) ≤ 2 ^ n := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
      linarith

/-- (3) の一般項の式 cₙ = (2ⁿ - 6(-1)ⁿ)/(2ⁿ + 3(-1)ⁿ) は漸化式 c_{n+1}(cₙ + 1) = 2 を満たす。 -/
theorem closedForm_rec (n : ℕ) :
    (2 ^ (n + 1) - 6 * (-1) ^ (n + 1)) / (2 ^ (n + 1) + 3 * (-1) ^ (n + 1)) *
      ((2 ^ n - 6 * (-1) ^ n) / (2 ^ n + 3 * (-1) ^ n) + 1) = (2 : ℝ) := by
  have h₀ := two_pow_add_ne_zero n
  have h₁ := two_pow_add_ne_zero (n + 1)
  rw [div_add_one h₀, div_mul_div_comm, div_eq_iff (mul_ne_zero h₁ h₀)]
  ring

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  -- (3) の一般項の式が条件を満たす
  refine ⟨fun n ↦ (2 ^ n - 6 * (-1) ^ n) / (2 ^ n + 3 * (-1) ^ n), ?_, fun n _ ↦ closedForm_rec n⟩
  norm_num

/-- 漸化式の右辺が 2 ≠ 0 なので aₙ + 1 ≠ 0。 -/
theorem a_add_one_ne_zero {a : ℕ → ℝ} (ha : Rec a) {n : ℕ} (hn : 1 ≤ n) : a n + 1 ≠ 0 := by
  intro h
  have := ha n hn
  rw [h, mul_zero] at this
  norm_num at this

/-- a_{n+1} + 2 = 2(aₙ + 2)/(aₙ + 1)。 -/
theorem succ_add_two {a : ℕ → ℝ} (ha : Rec a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) + 2 = 2 * (a n + 2) / (a n + 1) := by
  rw [eq_div_iff (a_add_one_ne_zero ha hn)]
  linear_combination ha n hn

/-- (1) aₙ ≠ -2 (n = 1, 2, 3, …)。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 1, a n ≠ -2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [ha.1]; norm_num
  | succ k hk ih =>
    -- a_{k+1} + 2 = 2(a_k + 2)/(a_k + 1) で，分子・分母とも 0 でない
    intro h
    have h₂ : a k + 2 ≠ 0 := fun h' ↦ ih (by linarith)
    have h₀ : 2 * (a k + 2) / (a k + 1) = 0 := by
      rw [← succ_add_two ha.2 hk, h]
      norm_num
    rcases div_eq_zero_iff.1 h₀ with h' | h'
    · exact h₂ (by linarith)
    · exact a_add_one_ne_zero ha.2 hk h'

/-- (2) bₙ = 1/(aₙ + 2) とおくと b_{n+1} = (1 - bₙ)/2。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) (b : ℕ → ℝ) (hb : ∀ n ≥ 1, b n = 1 / (a n + 2)) :
    ∀ n ≥ 1, b (n + 1) = (1 - b n) / 2 :=
  Common.ReciprocalSequence.part2 ha.2 (part1 ha) b hb

/-- b₁ = 1/(a₁ + 2) = -1/6。 -/
theorem b_one {a : ℕ → ℝ} (ha : Seq a) : 1 / (a 1 + 2) = -1 / 6 := by
  rw [ha.1]
  norm_num

/-- (2) の漸化式 b_{n+1} = -1/2 bₙ + 1/2 の特性方程式の解は 1/3 で，b₁ = -1/6 なので
bₙ = (-1/6 - 1/3)(-1/2)ⁿ⁻¹ + 1/3 = 1/3 + (-1/2)ⁿ。 -/
theorem b_eq {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, 1 / (a n + 2) = 1 / 3 + (-1 / 2) ^ n := by
  intro n hn
  have h := NyushiMath.eq_of_succ_eq_mul_add_of_one_le (a := fun m ↦ 1 / (a m + 2))
    (p := -1 / 2) (q := 1 / 2) (by norm_num)
    (fun k hk ↦ by
      rw [part2 ha (fun n ↦ 1 / (a n + 2)) (fun _ _ ↦ rfl) k hk]
      ring) hn
  simp only [b_one ha] at h
  rw [← pow_sub_one_mul (by omega : n ≠ 0)]
  linear_combination h

/-- (3) 一般項は aₙ = (2ⁿ - 6(-1)ⁿ)/(2ⁿ + 3(-1)ⁿ)。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, a n = (2 ^ n - 6 * (-1) ^ n) / (2 ^ n + 3 * (-1) ^ n) := by
  intro n hn
  have hd := two_pow_add_ne_zero n
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  -- bₙ = 1/3 + (-1/2)ⁿ = (2ⁿ + 3(-1)ⁿ)/(3·2ⁿ)
  have hb : 1 / (a n + 2) = (2 ^ n + 3 * (-1) ^ n) / (3 * 2 ^ n) := by
    rw [b_eq ha n hn, div_pow]
    field_simp
  -- aₙ = 1/bₙ - 2 = 3·2ⁿ/(2ⁿ + 3(-1)ⁿ) - 2（(1) より aₙ + 2 ≠ 0）
  have h₂ : a n + 2 ≠ 0 := fun h ↦ part1 ha n hn (by linarith)
  rw [div_eq_div_iff h₂ (by positivity)] at hb
  rw [eq_div_iff hd]
  linear_combination -hb

namespace Alt.Backward

/-- a_{n+1} = -2 ならば aₙ = -2（漸化式に代入すると -2(aₙ + 1) = 2）。 -/
theorem eq_neg_two_of_succ {a : ℕ → ℝ} (ha : Rec a) {n : ℕ} (hn : 1 ≤ n)
    (h : a (n + 1) = -2) : a n = -2 := by
  have := ha n hn
  rw [h] at this
  linarith

/-- a_{k+1} = -2 ならば，添字を逆にたどって a₁ = -2。 -/
theorem eq_neg_two_one {a : ℕ → ℝ} (ha : Rec a) :
    ∀ k : ℕ, a (k + 1) = -2 → a 1 = -2 := by
  intro k
  induction k with
  | zero => exact id
  | succ k ih => exact fun h ↦ ih (eq_neg_two_of_succ ha (by omega) h)

/-- (1) 別解（背理法）：aₙ ≠ -2 (n = 1, 2, 3, …)。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : ∀ n ≥ 1, a n ≠ -2 := by
  intro n hn h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := eq_neg_two_one ha.2 k h
  rw [ha.1] at this
  norm_num at this

end Alt.Backward

namespace Alt.Substitution

/-- bₙ = 1/(aₙ + 2) のとき，bₙ ≠ 0 で aₙ = 1/bₙ - 2。 -/
theorem a_eq {a : ℕ → ℝ} (ha : Seq a) (b : ℕ → ℝ) (hb : ∀ n ≥ 1, b n = 1 / (a n + 2))
    {n : ℕ} (hn : 1 ≤ n) : b n ≠ 0 ∧ a n = 1 / b n - 2 := by
  have h₂ : a n + 2 ≠ 0 := fun h ↦ part1 ha n hn (by linarith)
  rw [hb n hn]
  exact ⟨one_div_ne_zero h₂, by rw [one_div_one_div]; ring⟩

/-- (2) 別解（代入）：bₙ = 1/(aₙ + 2) とおくと b_{n+1} = (1 - bₙ)/2。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) (b : ℕ → ℝ) (hb : ∀ n ≥ 1, b n = 1 / (a n + 2)) :
    ∀ n ≥ 1, b (n + 1) = (1 - b n) / 2 := by
  intro n hn
  obtain ⟨h₀, e₀⟩ := a_eq ha b hb hn
  obtain ⟨h₁, e₁⟩ := a_eq ha b hb (n := n + 1) (by omega)
  -- aₙ = 1/bₙ - 2 を漸化式に代入すると (1/b_{n+1} - 2)(1/bₙ - 1) = 2
  have h := ha.2 n hn
  rw [e₀, e₁] at h
  -- 分母を払うと 1 - bₙ - 2b_{n+1} = 0
  field_simp at h
  linear_combination -h / 2

end Alt.Substitution

namespace Alt.Induction

/-- (3) 別解（数学的帰納法）：一般項は aₙ = (2ⁿ - 6(-1)ⁿ)/(2ⁿ + 3(-1)ⁿ)。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, a n = (2 ^ n - 6 * (-1) ^ n) / (2 ^ n + 3 * (-1) ^ n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [ha.1]; norm_num
  | succ k hk ih =>
    -- a_{k+1}(a_k + 1) = 2 と c_{k+1}(c_k + 1) = 2 で，a_k = c_k，a_k + 1 ≠ 0
    have h₁ := a_add_one_ne_zero ha.2 hk
    have h := ha.2 k hk
    rw [← closedForm_rec k, ← ih] at h
    exact mul_right_cancel₀ h₁ h

end Alt.Induction

namespace Alt.FixedPointRatio

/-- a_{n+1} - 1 = -(aₙ - 1)/(aₙ + 1)（漸化式より aₙ + 1 ≠ 0）。 -/
theorem succ_sub_one {a : ℕ → ℝ} (ha : Rec a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) - 1 = -(a n - 1) / (a n + 1) := by
  rw [eq_div_iff (a_add_one_ne_zero ha hn)]
  linear_combination ha n hn

/-- cₙ = (aₙ - 1)/(aₙ + 2) とおくと c_{n+1} = -cₙ/2（a_{n+1} - 1 と a_{n+1} + 2 の比をとる。
(1) より分母は 0 でない）。 -/
theorem c_succ {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    (a (n + 1) - 1) / (a (n + 1) + 2) = -1 / 2 * ((a n - 1) / (a n + 2)) := by
  have h₁ := a_add_one_ne_zero ha.2 hn
  have h₂ : a n + 2 ≠ 0 := fun h ↦ part1 ha n hn (by linarith)
  rw [succ_sub_one ha.2 hn, succ_add_two ha.2 hn]
  field_simp

/-- {cₙ} は初項 c₁ = 3/2，公比 -1/2 の等比数列なので cₙ = -3(-1/2)ⁿ。 -/
theorem c_eq {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, (a n - 1) / (a n + 2) = -3 * (-1 / 2) ^ n := by
  intro n hn
  rw [NyushiMath.eq_mul_pow_of_succ_of_one_le (a := fun m ↦ (a m - 1) / (a m + 2))
    (fun m hm ↦ c_succ ha hm) hn, ha.1, ← pow_sub_one_mul (by omega : n ≠ 0)]
  norm_num
  ring

/-- (3) 別解（不動点との差の比）：一般項は aₙ = (2ⁿ - 6(-1)ⁿ)/(2ⁿ + 3(-1)ⁿ)。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, a n = (2 ^ n - 6 * (-1) ^ n) / (2 ^ n + 3 * (-1) ^ n) := by
  intro n hn
  have h₂ : a n + 2 ≠ 0 := fun h ↦ part1 ha n hn (by linarith)
  -- aₙ - 1 = cₙ(aₙ + 2) を aₙ について解く
  have h := c_eq ha n hn
  rw [div_eq_iff h₂] at h
  have h₃ : (-1 / 2 : ℝ) ^ n * 2 ^ n = (-1) ^ n := by
    rw [← mul_pow]
    norm_num
  rw [eq_div_iff (two_pow_add_ne_zero n)]
  linear_combination 2 ^ n * h - 3 * (a n + 2) * h₃

end Alt.FixedPointRatio

end NyushiMath.Hokkaido.Y2026.Science.Problem01
