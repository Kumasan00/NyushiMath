module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.LateScience.Problem04

open Real Filter Topology

/-- 関数 f_n(x)：n = 1 のとき 1，n ≥ 2 のとき (x - x²)^(n-1)/(n-1)!（n ≥ 1 でだけ使う）。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ :=
  if n = 1 then 1 else (x - x ^ 2) ^ (n - 1) / ((n - 1).factorial : ℝ)

/-- 定積分 I_n = ∫₀¹ f_n(x) sin x dx。 -/
noncomputable def I (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, f n x * sin x

/-- (1) I₁ = 1 - cos 1，I₂ = 2 - 2cos 1 - sin 1。 -/
theorem part1 : I 1 = 1 - cos 1 ∧ I 2 = 2 - 2 * cos 1 - sin 1 := by
  sorry

/-- (2) lim_{n→∞} I_n = 0。 -/
theorem part2 : Tendsto I atTop (𝓝 0) := by
  sorry

/-- (3) 整数 a_n，b が，すべての n ≥ 1 で f_{n+2}'' = a_n f_{n+1} + b f_n を満たすのは，
a_n = -4n - 2（n ≥ 1），b = 1 のときに限る。 -/
theorem part3 (a : ℕ → ℤ) (b : ℤ) :
    (∀ n, 1 ≤ n → ∀ x, deriv^[2] (f (n + 2)) x = a n * f (n + 1) x + b * f n x) ↔
      (∀ n, 1 ≤ n → a n = -4 * (n : ℤ) - 2) ∧ b = 1 := by
  sorry

/-- (4) I_{n+2} = (4n + 2) I_{n+1} - I_n（n ≥ 1）。 -/
theorem part4 (n : ℕ) (hn : 1 ≤ n) : I (n + 2) = (4 * n + 2) * I (n + 1) - I n := by
  sorry

/-- (5) 各 n ≥ 1 に対し，I_n / sin 1 = p_n + q_n tan(1/2) を満たす整数 p_n，q_n が存在する。 -/
theorem part5 (n : ℕ) (hn : 1 ≤ n) : ∃ p q : ℤ, I n / sin 1 = p + q * tan (1 / 2) := by
  sorry

/-- (6) tan(1/2) は無理数である。 -/
theorem part6 : Irrational (tan (1 / 2)) := by
  sorry

end NyushiMath.UEC.Y2026.LateScience.Problem04
