module

public import Mathlib

/-!
# 一橋大学 2025年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.Humanities.Problem01

/-- n の正の約数の個数 d(n)。 -/
def d (n : ℕ) : ℕ := n.divisors.card

/-- f(n) = d(n)/√n。 -/
noncomputable def f (n : ℕ) : ℝ := d n / √n

/-- (1) f(2025) = 1/3。 -/
theorem part1 : f 2025 = 1 / 3 := by
  sorry

/-- (2) 素数 p と正の整数 k で f(p^k) ≤ f(p^(k+1)) を満たすのは (p, k) = (2, 1) のときだけ。 -/
theorem part2 (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    f (p ^ k) ≤ f (p ^ (k + 1)) ↔ p = 2 ∧ k = 1 := by
  sorry

/-- (3) 正の整数 n に対する f(n) の最大値は √3 で，最大となる n は 12 だけ。 -/
theorem part3 :
    IsGreatest (f '' {n | 0 < n}) √3 ∧ ∀ n, 0 < n → (f n = √3 ↔ n = 12) := by
  sorry

end NyushiMath.Hitotsubashi.Y2025.Humanities.Problem01
