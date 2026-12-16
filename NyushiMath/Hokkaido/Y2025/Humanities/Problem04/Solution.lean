module

public import Mathlib

/-!
# 北海道大学 2025年度入試 文系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.Humanities.Problem04

/-- f の条件：f のとりうる値は 0 でない実数，すべての実数 x およびすべての整数 n について
f(nx) = {f(x)}ⁿ，さらに f(1) = 2。 -/
def IsF (f : ℝ → ℝ) : Prop :=
  (∀ x, f x ≠ 0) ∧ (∀ (x : ℝ) (n : ℤ), f (n * x) = f x ^ n) ∧ f 1 = 2

/-- 条件を満たす f が存在する：f(x) = 2ˣ。 -/
theorem exists_isF : ∃ f, IsF f := by
  refine ⟨fun x ↦ (2 : ℝ) ^ x, fun x ↦ by positivity, fun x n ↦ ?_, Real.rpow_one 2⟩
  dsimp only
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_intCast]

/-- (1) f(n) ≤ 100 となるような最大の整数 n は 6。 -/
theorem part1 (f : ℝ → ℝ) (hf : IsF f) : IsGreatest {n : ℤ | f n ≤ 100} 6 := by
  sorry

/-- (2) すべての実数 x について f(x) > 0。 -/
theorem part2 (f : ℝ → ℝ) (hf : IsF f) (x : ℝ) : 0 < f x := by
  sorry

/-- (3) f(0.25) = ⁴√2。 -/
theorem part3 (f : ℝ → ℝ) (hf : IsF f) : f (1 / 4) = 2 ^ ((1 : ℝ) / 4) := by
  sorry

/-- (4) a が有理数のとき，f(a) = 2ᵃ。 -/
theorem part4 (f : ℝ → ℝ) (hf : IsF f) (a : ℚ) : f a = 2 ^ (a : ℝ) := by
  sorry

end NyushiMath.Hokkaido.Y2025.Humanities.Problem04
