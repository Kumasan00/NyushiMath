module

public import Mathlib
public import NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence.Solution
import NyushiMath.Lib.Recurrence

/-!
# 北海道大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Humanities/Problem02/README.md)

(1) の漸化式の変形が理系 第1問 (2) と共通。初項は文系では 4，理系では -8 である。
設定と共通部分の証明は `NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence` にある。
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Humanities.Problem02

open NyushiMath.Hokkaido.Y2026.Common.ReciprocalSequence

/-- 数列 {aₙ} の条件：すべての項が正で，a₁ = 4，a_{n+1}(aₙ + 1) = 2 (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop := (∀ n ≥ 1, 0 < a n) ∧ a 1 = 4 ∧ Rec a

/-- (2) の一般項の分母は正：2ⁿ + (-1)ⁿ > 0。 -/
theorem two_pow_add_pos (n : ℕ) : 0 < (2 : ℝ) ^ n + (-1) ^ n := by
  rcases n with _ | n
  · norm_num
  · -- 2^{n+1} ≥ 2，(-1)^{n+1} ≥ -1
    have h₂ : (2 : ℝ) ^ 1 ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rcases neg_one_pow_eq_or ℝ (n + 1) with h | h <;> rw [h] <;> linarith

/-- n ≥ 1 のとき (2) の一般項の分子は正：2ⁿ - 2(-1)ⁿ > 0（n = 1 なら 4，n ≥ 2 なら 2ⁿ ≥ 4）。 -/
theorem two_pow_sub_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (2 : ℝ) ^ n - 2 * (-1) ^ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    norm_num
  · have h₄ : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
    rcases neg_one_pow_eq_or ℝ n with h' | h' <;> rw [h'] <;> linarith

/-- (2) の一般項の式 cₙ = (2ⁿ - 2(-1)ⁿ)/(2ⁿ + (-1)ⁿ) は漸化式 c_{n+1}(cₙ + 1) = 2 を満たす。 -/
theorem closedForm_rec (n : ℕ) :
    (2 ^ (n + 1) - 2 * (-1) ^ (n + 1)) / (2 ^ (n + 1) + (-1) ^ (n + 1)) *
      ((2 ^ n - 2 * (-1) ^ n) / (2 ^ n + (-1) ^ n) + 1) = (2 : ℝ) := by
  have h₀ := (two_pow_add_pos n).ne'
  have h₁ := (two_pow_add_pos (n + 1)).ne'
  rw [div_add_one h₀, div_mul_div_comm, div_eq_iff (mul_ne_zero h₁ h₀)]
  ring

/-- 条件を満たす数列（すべての項が正であるものを含めて）が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  -- (2) の一般項の式が条件を満たす（n ≥ 1 で分子・分母とも正）
  refine ⟨fun n ↦ (2 ^ n - 2 * (-1) ^ n) / (2 ^ n + (-1) ^ n),
    fun n hn ↦ div_pos (two_pow_sub_pos hn) (two_pow_add_pos n), ?_,
    fun n _ ↦ closedForm_rec n⟩
  norm_num

/-- (1) bₙ = 1/(aₙ + 2) とおくと b_{n+1} = (1 - bₙ)/2。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) (b : ℕ → ℝ) (hb : ∀ n ≥ 1, b n = 1 / (a n + 2)) :
    ∀ n ≥ 1, b (n + 1) = (1 - b n) / 2 :=
  -- すべての項が正なので aₙ ≠ -2
  Common.ReciprocalSequence.part2 ha.2.2 (fun n hn h ↦ by linarith [ha.1 n hn]) b hb

/-- b₁ = 1/(a₁ + 2) = 1/6。 -/
theorem b_one {a : ℕ → ℝ} (ha : Seq a) : 1 / (a 1 + 2) = 1 / 6 := by
  rw [ha.2.1]
  norm_num

/-- (1) の漸化式を b_{n+1} - 1/3 = -1/2 (bₙ - 1/3) と変形する。 -/
theorem b_sub_third {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, 1 / (a (n + 1) + 2) - 1 / 3 = -1 / 2 * (1 / (a n + 2) - 1 / 3) := by
  intro n hn
  rw [part1 ha (fun n ↦ 1 / (a n + 2)) (fun _ _ ↦ rfl) n hn]
  ring

/-- {bₙ - 1/3} は初項 -1/6，公比 -1/2 の等比数列なので bₙ = 1/3 + (1/3)(-1/2)ⁿ。 -/
theorem b_eq {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, 1 / (a n + 2) = 1 / 3 + 1 / 3 * (-1 / 2) ^ n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- 添字を 1 ずらした数列 b_{m+1} - 1/3 に等比数列の一般項の公式を使う
  have h := NyushiMath.eq_mul_pow_of_succ (a := fun m ↦ 1 / (a (m + 1) + 2) - 1 / 3)
    (fun m ↦ b_sub_third ha (m + 1) (by omega)) m
  simp only [zero_add, b_one ha] at h
  rw [pow_succ]
  linear_combination h

/-- (2) 一般項は aₙ = (2ⁿ - 2(-1)ⁿ)/(2ⁿ + (-1)ⁿ)。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, a n = (2 ^ n - 2 * (-1) ^ n) / (2 ^ n + (-1) ^ n) := by
  intro n hn
  have hd := (two_pow_add_pos n).ne'
  -- bₙ = 1/3 + (1/3)(-1/2)ⁿ = (2ⁿ + (-1)ⁿ)/(3·2ⁿ)
  have hb : 1 / (a n + 2) = (2 ^ n + (-1) ^ n) / (3 * 2 ^ n) := by
    rw [b_eq ha n hn, div_pow]
    field_simp
  -- aₙ = 1/bₙ - 2 = 3·2ⁿ/(2ⁿ + (-1)ⁿ) - 2（すべての項が正なので aₙ + 2 ≠ 0）
  have h₂ : a n + 2 ≠ 0 := by linarith [ha.1 n hn]
  rw [div_eq_div_iff h₂ (by positivity)] at hb
  rw [eq_div_iff hd]
  linear_combination -hb

namespace Alt.Substitution

/-- bₙ = 1/(aₙ + 2) のとき，bₙ ≠ 0 で aₙ = 1/bₙ - 2（すべての項が正なので aₙ + 2 ≠ 0）。 -/
theorem a_eq {a : ℕ → ℝ} (ha : Seq a) (b : ℕ → ℝ) (hb : ∀ n ≥ 1, b n = 1 / (a n + 2))
    {n : ℕ} (hn : 1 ≤ n) : b n ≠ 0 ∧ a n = 1 / b n - 2 := by
  have h₂ : a n + 2 ≠ 0 := by linarith [ha.1 n hn]
  rw [hb n hn]
  exact ⟨one_div_ne_zero h₂, by rw [one_div_one_div]; ring⟩

/-- (1) 別解（代入）：bₙ = 1/(aₙ + 2) とおくと b_{n+1} = (1 - bₙ)/2。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) (b : ℕ → ℝ) (hb : ∀ n ≥ 1, b n = 1 / (a n + 2)) :
    ∀ n ≥ 1, b (n + 1) = (1 - b n) / 2 := by
  intro n hn
  obtain ⟨h₀, e₀⟩ := a_eq ha b hb hn
  obtain ⟨h₁, e₁⟩ := a_eq ha b hb (n := n + 1) (by omega)
  -- aₙ = 1/bₙ - 2 を漸化式に代入すると (1/b_{n+1} - 2)(1/bₙ - 1) = 2
  have h := ha.2.2 n hn
  rw [e₀, e₁] at h
  -- 分母を払うと 1 - bₙ - 2b_{n+1} = 0
  field_simp at h
  linear_combination -h / 2

end Alt.Substitution

namespace Alt.Induction

/-- (2) 別解（数学的帰納法）：一般項は aₙ = (2ⁿ - 2(-1)ⁿ)/(2ⁿ + (-1)ⁿ)。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, a n = (2 ^ n - 2 * (-1) ^ n) / (2 ^ n + (-1) ^ n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [ha.2.1]; norm_num
  | succ k hk ih =>
    -- a_{k+1}(a_k + 1) = 2 と c_{k+1}(c_k + 1) = 2 で，a_k = c_k，a_k + 1 ≠ 0
    have h₁ : a k + 1 ≠ 0 := by linarith [ha.1 k hk]
    have h := ha.2.2 k hk
    rw [← closedForm_rec k, ← ih] at h
    exact mul_right_cancel₀ h₁ h

end Alt.Induction

namespace Alt.FixedPointRatio

/-- a_{n+1} - 1 = -(aₙ - 1)/(aₙ + 1)（すべての項が正なので aₙ + 1 ≠ 0）。 -/
theorem succ_sub_one {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) - 1 = -(a n - 1) / (a n + 1) := by
  have h₁ : a n + 1 ≠ 0 := by linarith [ha.1 n hn]
  rw [eq_div_iff h₁]
  linear_combination ha.2.2 n hn

/-- a_{n+1} + 2 = 2(aₙ + 2)/(aₙ + 1)（すべての項が正なので aₙ + 1 ≠ 0）。 -/
theorem succ_add_two {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) + 2 = 2 * (a n + 2) / (a n + 1) := by
  have h₁ : a n + 1 ≠ 0 := by linarith [ha.1 n hn]
  rw [eq_div_iff h₁]
  linear_combination ha.2.2 n hn

/-- cₙ = (aₙ - 1)/(aₙ + 2) とおくと c_{n+1} = -cₙ/2（上の2式の比をとる）。 -/
theorem c_succ {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    (a (n + 1) - 1) / (a (n + 1) + 2) = -1 / 2 * ((a n - 1) / (a n + 2)) := by
  have h₁ : a n + 1 ≠ 0 := by linarith [ha.1 n hn]
  have h₂ : a n + 2 ≠ 0 := by linarith [ha.1 n hn]
  rw [succ_sub_one ha hn, succ_add_two ha hn]
  field_simp

/-- {cₙ} は初項 c₁ = 1/2，公比 -1/2 の等比数列なので cₙ = -(-1/2)ⁿ。 -/
theorem c_eq {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, (a n - 1) / (a n + 2) = -(-1 / 2) ^ n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- 添字を 1 ずらした数列 c_{m+1} に等比数列の一般項の公式を使う
  rw [NyushiMath.eq_mul_pow_of_succ (a := fun m ↦ (a (m + 1) - 1) / (a (m + 1) + 2))
    (fun m ↦ c_succ ha (n := m + 1) (by omega)) m, zero_add, ha.2.1, pow_succ]
  norm_num
  ring

/-- (2) 別解（不動点との差の比）：一般項は aₙ = (2ⁿ - 2(-1)ⁿ)/(2ⁿ + (-1)ⁿ)。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) :
    ∀ n ≥ 1, a n = (2 ^ n - 2 * (-1) ^ n) / (2 ^ n + (-1) ^ n) := by
  intro n hn
  have hd := (two_pow_add_pos n).ne'
  have h₂ : a n + 2 ≠ 0 := by linarith [ha.1 n hn]
  -- aₙ - 1 = cₙ(aₙ + 2) を aₙ について解く
  have h := c_eq ha n hn
  rw [div_eq_iff h₂] at h
  have h₃ : (-1 / 2 : ℝ) ^ n * 2 ^ n = (-1) ^ n := by
    rw [← mul_pow]
    norm_num
  rw [eq_div_iff hd]
  linear_combination 2 ^ n * h - (a n + 2) * h₃

end Alt.FixedPointRatio

end NyushiMath.Hokkaido.Y2026.Humanities.Problem02
