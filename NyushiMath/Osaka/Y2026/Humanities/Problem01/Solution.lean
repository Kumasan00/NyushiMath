module

public import Mathlib

/-!
# 大阪大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Humanities.Problem01

/-- 正の実数の列 {aₙ} の定義：a₁ = 1，a₂ = 2，a_{n+2} = 3ⁿ a_{n+1}² / aₙ (n = 1, 2, 3, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  (∀ n ≥ 1, 0 < a n) ∧ a 1 = 1 ∧ a 2 = 2 ∧
    ∀ n ≥ 1, a (n + 2) = 3 ^ n * a (n + 1) ^ 2 / a n

/-- bₙ = log₂ a_{n+1} - log₂ aₙ (n = 1, 2, 3, …)。 -/
noncomputable def b (a : ℕ → ℝ) (n : ℕ) : ℝ := Real.logb 2 (a (n + 1)) - Real.logb 2 (a n)

/-- 漸化式の両辺の log₂ をとると
log₂ a_{n+2} = n log₂ 3 + 2 log₂ a_{n+1} - log₂ aₙ。 -/
theorem logb_rec {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (a (n + 2)) =
      n * Real.logb 2 3 + 2 * Real.logb 2 (a (n + 1)) - Real.logb 2 (a n) := by
  obtain ⟨hpos, -, -, hrec⟩ := ha
  have h0 := hpos n hn
  have h1 := hpos (n + 1) (by omega)
  rw [hrec n hn, Real.logb_div (by positivity) h0.ne', Real.logb_mul (by positivity)
    (by positivity), Real.logb_pow, Real.logb_pow]
  ring

/-- {bₙ} の漸化式：b_{n+1} = bₙ + n log₂ 3。 -/
theorem b_succ {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a (n + 1) = b a n + n * Real.logb 2 3 := by
  unfold b
  rw [show n + 1 + 1 = n + 2 by ring, logb_rec ha hn]
  ring

/-- 初項：b₁ = log₂ 2 - log₂ 1 = 1。 -/
theorem b_one {a : ℕ → ℝ} (ha : Seq a) : b a 1 = 1 := by
  obtain ⟨-, h1, h2, -⟩ := ha
  simp [b, h1, h2]

/-- (1) bₙ = 1 + n(n - 1)/2 · log₂ 3。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    b a n = 1 + (n : ℝ) * (n - 1) / 2 * Real.logb 2 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp [b_one ha]
  | succ n hn ih =>
    rw [b_succ ha hn, ih]
    push_cast
    ring

/-- log₂ aₙ = log₂ a₁ + Σ_{k=1}^{n-1} bₖ = (n - 1) + n(n - 1)(n - 2)/6 · log₂ 3。 -/
theorem logb_a {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (a n) = (n - 1 : ℝ) + (n : ℝ) * (n - 1) * (n - 2) / 6 * Real.logb 2 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp [ha.2.1]
  | succ n hn ih =>
    rw [show Real.logb 2 (a (n + 1)) = b a n + Real.logb 2 (a n) by unfold b; ring,
      part1 ha hn, ih]
    push_cast
    ring

/-- (2) aₙ = 2^{n-1} · 3^{n(n-1)(n-2)/6}。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    a n = 2 ^ (n - 1) * (3 : ℝ) ^ ((n : ℝ) * (n - 1) * (n - 2) / 6) := by
  have hpos := ha.1 n hn
  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hpos, logb_a ha hn,
    Real.rpow_add (by norm_num), mul_comm _ (Real.logb 2 3), Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), ← Real.rpow_natCast,
    Nat.cast_sub hn, Nat.cast_one]

end NyushiMath.Osaka.Y2026.Humanities.Problem01
