module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/Science/Problem04/README.md)

数列は `ℕ → ℝ` で表し，n = 0 の項は使わない。bₙ，cₙ，Sₙ，Tₙ は {aₙ} から定まるので，`a` を引数にとる
関数で表す。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.Science.Problem04

open Filter Topology

/-- 数列 {aₙ} の条件：a₂ = 4，a₄ = 32，a_{n+2} = 4(a_{n+1} - aₙ) (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 2 = 4 ∧ a 4 = 32 ∧ ∀ n ≥ 1, a (n + 2) = 4 * (a (n + 1) - a n)

/-- (2) bₙ = a_{n+1} - 2aₙ。 -/
def b (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n + 1) - 2 * a n

/-- (3) cₙ = aₙ / 2ⁿ。 -/
noncomputable def c (a : ℕ → ℝ) (n : ℕ) : ℝ := a n / 2 ^ n

/-- (4) Sₙ = Σ_{k=1}^{n} aₖ。 -/
def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, a k

/-- (4) Tₙ = Σ_{k=1}^{n} bₖ。 -/
def T (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, b a k

/-- 条件を満たす数列 {aₙ} が存在する（a₁ が与えられていないので，問題の前提として示す）。 -/
theorem exists_seq : ∃ a, Seq a := by
  sorry

/-- (1) a₁ = 1，a₃ = 12。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : a 1 = 1 ∧ a 3 = 12 := by
  sorry

/-- (2) b_{n+1} = 2bₙ であり，bₙ = 2ⁿ。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) :
    (∀ n ≥ 1, b a (n + 1) = 2 * b a n) ∧ ∀ n ≥ 1, b a n = 2 ^ n := by
  sorry

/-- (3) c_{n+1} = cₙ + 1/2 であり，cₙ = n/2，aₙ = n 2ⁿ⁻¹。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) :
    (∀ n ≥ 1, c a (n + 1) = c a n + 1 / 2) ∧ (∀ n ≥ 1, c a n = n / 2) ∧
      ∀ n ≥ 1, a n = n * 2 ^ (n - 1) := by
  sorry

/-- (4) Tₙ = 2ⁿ⁺¹ - 2，Sₙ = (n - 1)2ⁿ + 1。 -/
theorem part4 {a : ℕ → ℝ} (ha : Seq a) :
    (∀ n ≥ 1, T a n = 2 ^ (n + 1) - 2) ∧ ∀ n ≥ 1, S a n = ((n : ℝ) - 1) * 2 ^ n + 1 := by
  sorry

/-- (5) lim_{n→∞} (2ⁿ/n) Σ_{k=1}^{n} aₖ / a_{n+k} = 1 - log 2。 -/
theorem part5 {a : ℕ → ℝ} (ha : Seq a) :
    Tendsto (fun n : ℕ ↦ 2 ^ n / n * ∑ k ∈ Finset.Icc 1 n, a k / a (n + k)) atTop
      (𝓝 (1 - Real.log 2)) := by
  sorry

end NyushiMath.UEC.Y2026.Science.Problem04
