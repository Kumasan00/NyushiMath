module

public import Mathlib

/-!
# 大阪大学 2025年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Humanities.Problem02

/-- 数列 {aₙ} の定義：a₁ = 1，a_{n+1} = (2n - 1)/(2n) · aₙ (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 1 ∧ ∀ n ≥ 1, a (n + 1) = (2 * (n : ℝ) - 1) / (2 * n) * a n

/-- 漸化式より，n ≥ 1 のとき n a_{n+1} = (2n - 1)/2 · aₙ。 -/
theorem mul_succ_eq {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * a (n + 1) = (2 * n - 1) / 2 * a n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [ha.2 n hn]
  field_simp

/-- (1) 正の整数 k, ℓ に対して
k/(k + ℓ - 1) · a_{k+1} a_ℓ + ℓ/(k + ℓ - 1) · a_k a_{ℓ+1} = a_k a_ℓ。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (k : ℝ) / (k + ℓ - 1) * a (k + 1) * a ℓ + (ℓ : ℝ) / (k + ℓ - 1) * a k * a (ℓ + 1) =
      a k * a ℓ := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hkℓ : (k : ℝ) + ℓ - 1 ≠ 0 := by linarith
  have h₁ := mul_succ_eq ha hk
  have h₂ := mul_succ_eq ha hℓ
  calc (k : ℝ) / (k + ℓ - 1) * a (k + 1) * a ℓ + (ℓ : ℝ) / (k + ℓ - 1) * a k * a (ℓ + 1)
      = 1 / (k + ℓ - 1) * ((k * a (k + 1)) * a ℓ + a k * (ℓ * a (ℓ + 1))) := by ring
    _ = 1 / (k + ℓ - 1) * ((k + ℓ - 1) * (a k * a ℓ)) := by rw [h₁, h₂]; ring
    _ = a k * a ℓ := by field_simp

/-- S₁ = a₁ a₁ = 1。 -/
theorem sum_one {a : ℕ → ℝ} (ha : Seq a) : ∑ k ∈ Finset.Icc 1 1, a k * a (1 - k + 1) = 1 := by
  simp [ha.1]

/-- (1) で ℓ = m - k + 1 とすると，1 ≤ k ≤ m のとき
k/m · a_{k+1} a_{m-k+1} + (m - k + 1)/m · a_k a_{m-k+2} = a_k a_{m-k+1}。 -/
theorem term_eq {a : ℕ → ℝ} (ha : Seq a) {m k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    (k : ℝ) / m * a (k + 1) * a (m - k + 1) + ((m : ℝ) - k + 1) / m * a k * a (m - k + 2) =
      a k * a (m - k + 1) := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hk
  have h := part1 ha (k := k) (ℓ := m - k + 1) (by omega) (by omega)
  have hc : ((m - k + 1 : ℕ) : ℝ) = m - k + 1 := by push_cast [Nat.cast_sub h₂]; ring
  have hs : (k : ℝ) + ((m : ℝ) - k + 1) - 1 = m := by ring
  rw [hc, hs] at h
  simpa using h

/-- 和の添字をずらす：∑_{k=1}^{m} f(k + 1) = ∑_{k=1}^{m} f(k) + f(m + 1) - f(1)。 -/
theorem sum_Icc_shift (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f (k + 1) = ∑ k ∈ Finset.Icc 1 m, f k + f (m + 1) - f 1 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- 添字をずらすと ∑_{k=1}^{m} k/m · a_{k+1} a_{m-k+1}
= ∑_{k=1}^{m} (k - 1)/m · a_k a_{m-k+2} + a_{m+1} a_1。 -/
theorem sum_shift (a : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / m * a (k + 1) * a (m - k + 1) =
      ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1) / m * a k * a (m - k + 2) + a (m + 1) * a 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h := sum_Icc_shift (fun j ↦ ((j : ℝ) - 1) / m * a j * a (m + 2 - j)) m
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sub_self, zero_div,
    zero_mul, sub_zero] at h
  have e1 : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / m * a (k + 1) * a (m - k + 1) =
      ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / m * a (k + 1) * a (m + 2 - (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, h₂⟩ := Finset.mem_Icc.1 hk
    congr 2
    omega
  have e2 : ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1) / m * a k * a (m - k + 2) =
      ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - 1) / m * a k * a (m + 2 - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, h₂⟩ := Finset.mem_Icc.1 hk
    congr 2
    omega
  have e3 : m + 2 - (m + 1) = 1 := by omega
  rw [e1, e2, h, e3, div_self hm']
  ring

/-- Sₘ = ∑_{k=1}^{m} a_k a_{m-k+1} とおくと，m ≥ 1 のとき S_{m+1} = Sₘ。 -/
theorem sum_succ {a : ℕ → ℝ} (ha : Seq a) {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.Icc 1 (m + 1), a k * a (m + 1 - k + 1) =
      ∑ k ∈ Finset.Icc 1 m, a k * a (m - k + 1) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  calc ∑ k ∈ Finset.Icc 1 (m + 1), a k * a (m + 1 - k + 1)
      = ∑ k ∈ Finset.Icc 1 m, a k * a (m - k + 2) + a (m + 1) * a 1 := by
        rw [Finset.sum_Icc_succ_top (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨_, h₂⟩ := Finset.mem_Icc.1 hk
          congr 2
          omega
        · simp
    _ = ∑ k ∈ Finset.Icc 1 m, (((k : ℝ) - 1) / m + ((m : ℝ) - k + 1) / m) * a k * a (m - k + 2)
          + a (m + 1) * a 1 := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← add_div]
        field_simp
        ring
    _ = ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / m * a (k + 1) * a (m - k + 1) +
          ∑ k ∈ Finset.Icc 1 m, ((m : ℝ) - k + 1) / m * a k * a (m - k + 2) := by
        rw [sum_shift a hm, add_right_comm, ← Finset.sum_add_distrib]
        congr 2
        funext k
        ring
    _ = ∑ k ∈ Finset.Icc 1 m, a k * a (m - k + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ term_eq ha hk

/-- (2) 正の整数 m に対して ∑_{k=1}^{m} a_k a_{m-k+1} = 1。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.Icc 1 m, a k * a (m - k + 1) = 1 := by
  induction m, hm using Nat.le_induction with
  | base => exact sum_one ha
  | succ n hn ih => rw [sum_succ ha hn, ih]

end NyushiMath.Osaka.Y2025.Humanities.Problem02
