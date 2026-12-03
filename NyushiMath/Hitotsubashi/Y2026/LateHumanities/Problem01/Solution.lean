module

public import Mathlib

/-!
# 一橋大学 2026年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/LateHumanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem01

/-- 式 (√(3m) + √(3n - 1)) / (√(3m) - √(3n - 1))。 -/
noncomputable def expr (m n : ℕ) : ℝ :=
  (√(3 * m) + √(3 * n - 1)) / (√(3 * m) - √(3 * n - 1))

/-- 正の整数 m, n を用いて式の形に表される 1 以上 10 以下の整数は 2, 5, 8 である。 -/
theorem main (k : ℤ) :
    (1 ≤ k ∧ k ≤ 10 ∧ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ expr m n = k) ↔
      k ∈ ({2, 5, 8} : Set ℤ) := by
  sorry

end NyushiMath.Hitotsubashi.Y2026.LateHumanities.Problem01
