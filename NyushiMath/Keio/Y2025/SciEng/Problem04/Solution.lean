module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 理工学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem04/README.md)

3/2 乗は実数の指数の累乗 `x ^ (3 / 2 : ℝ)` で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem04

open Filter Finset Real
open scoped Topology

/-- I_n = ∫_1^n (1/x)^(3/2) dx。 -/
noncomputable def I (n : ℕ) : ℝ := ∫ x in (1 : ℝ)..n, (1 / x) ^ (3 / 2 : ℝ)

/-- S_n = Σ_{k=1}^n (1/k)^(3/2)。 -/
noncomputable def S (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (1 / (k : ℝ)) ^ (3 / 2 : ℝ)

/-- (5) の条件：f は微分可能で，区間 [0, 2π] で f' は連続かつ |f'(x)| ≦ M。 -/
def IsF (M : ℝ) (f : ℝ → ℝ) : Prop :=
  Differentiable ℝ f ∧ ContinuousOn (deriv f) (Set.Icc 0 (2 * π)) ∧
    ∀ x ∈ Set.Icc 0 (2 * π), |deriv f x| ≤ M

/-- a_k = ∫_0^{2π} f(x) cos kx dx。 -/
noncomputable def a (f : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x in 0..2 * π, f x * cos (k * x)

/-- T_n = Σ_{k=1}^n |a_k|^(3/2)。 -/
noncomputable def T (f : ℝ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, |a f k| ^ (3 / 2 : ℝ)

/-- (1) (ト) n → ∞ のとき I_n → 2。 -/
theorem part1 : Tendsto I atTop (𝓝 2) := by
  sorry

/-- (2) すべての自然数 n に対して S_n < 1 + 5√2/4。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : S n < 1 + 5 * √2 / 4 := by
  sorry

/-- (3) (ナ) ∫_0^{π/2} x cos 5x dx = π/10 - 1/25。 -/
theorem part3 : ∫ x in 0..π / 2, x * cos (5 * x) = π / 10 - 1 / 25 := by
  sorry

/-- (4) (ニ) 自然数 k に対して ∫_0^{2π} |sin kx| dx = 4。 -/
theorem part4 (k : ℕ) (hk : 1 ≤ k) : ∫ x in 0..2 * π, |sin (k * x)| = 4 := by
  sorry

/-- (5) すべての自然数 n に対して T_n < 23M^(3/2)。 -/
theorem part5 {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ} (hf : IsF M f) (n : ℕ) (hn : 1 ≤ n) :
    T f n < 23 * M ^ (3 / 2 : ℝ) := by
  sorry

end NyushiMath.Keio.Y2025.SciEng.Problem04
