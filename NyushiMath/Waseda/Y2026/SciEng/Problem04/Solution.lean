module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem04

/-- 数列 a(1)，a(2)，a(3)，… の定義：a(1) = 2，
a(2n) = 3a(n) + 1，a(2n + 1) = 3a(n) + 2 (n = 1, 2, …)。 -/
def Seq (a : ℕ → ℝ) : Prop :=
  a 1 = 2 ∧ ∀ n ≥ 1, a (2 * n) = 3 * a n + 1 ∧ a (2 * n + 1) = 3 * a n + 2

/-- 条件を満たす数列が存在する。 -/
theorem exists_seq : ∃ a, Seq a := by
  -- m の 2 進法の各桁に 1 を足し，3 進法の桁として読んだ数を a(m) とする。
  refine ⟨fun m ↦ (Nat.ofDigits 3 ((Nat.digits 2 m).map (· + 1)) : ℕ), by norm_num, fun n hn ↦ ?_⟩
  have h₀ : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
    simpa using Nat.digits_add 2 (by norm_num) 0 n (by norm_num) (Or.inr (by omega))
  have h₁ : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
    simpa [add_comm] using Nat.digits_add 2 (by norm_num) 1 n (by norm_num) (Or.inl (by norm_num))
  simp only [h₀, h₁, List.map_cons, Nat.ofDigits_cons]
  push_cast
  constructor <;> ring

/-- (2) の条件：b₀，b₁，…，bₙ はそれぞれ 1 または 2 で，a(2ⁿ + 1) = ∑_{k=0}^{n} bₖ · 3ᵏ。 -/
def IsExpansion (a : ℕ → ℝ) (n : ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ k ≤ n, b k = 1 ∨ b k = 2) ∧ a (2 ^ n + 1) = ∑ k ∈ Finset.range (n + 1), b k * 3 ^ k

/-- (1) a(7) = 26，a(9) = 68。 -/
theorem part1 {a : ℕ → ℝ} (ha : Seq a) : a 7 = 26 ∧ a 9 = 68 := by
  sorry

/-- (2) 自然数 n に対して，a(2ⁿ + 1) を表す b₀，b₁，…，bₙ は
b₀ = bₙ = 2，bₖ = 1（1 ≦ k ≦ n - 1）に限り，これは実際に a(2ⁿ + 1) を表す。 -/
theorem part2 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℝ) :
    IsExpansion a n b ↔ b 0 = 2 ∧ b n = 2 ∧ ∀ k, 1 ≤ k → k ≤ n - 1 → b k = 1 := by
  sorry

/-- (3) 自然数 n に対して，∑_{k=1}^{2ⁿ-1} a(k) = (11 · 6ⁿ - 15 · 2ⁿ + 4)/20。 -/
theorem part3 {a : ℕ → ℝ} (ha : Seq a) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (2 ^ n - 1), a k = (11 * 6 ^ n - 15 * 2 ^ n + 4) / 20 := by
  sorry

end NyushiMath.Waseda.Y2026.SciEng.Problem04
