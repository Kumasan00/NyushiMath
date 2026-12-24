module

public import Mathlib

/-!
# 東京慈恵会医科大学 2025年度入試 医学科 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2025/Medicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2025.Medicine.Problem04

open scoped ComplexConjugate

/-- 条件：z は実数ではない複素数で，z + 1/(z - 1) は正の実数（虚部が 0 で，実部が正）。 -/
def Admissible (z : ℂ) : Prop :=
  z.im ≠ 0 ∧ (z + 1 / (z - 1)).im = 0 ∧ 0 < (z + 1 / (z - 1)).re

/-- 値の範囲を求める量 |1/(z - 1) - (z - z̄)/2 + 1|（z̄ は z に共役な複素数）。 -/
noncomputable def f (z : ℂ) : ℝ := ‖1 / (z - 1) - (z - conj z) / 2 + 1‖

/-- |1/(z - 1) - (z - z̄)/2 + 1| がとり得る値の範囲は，√13/2 より大きく 4√3/3 以下の実数全体。 -/
theorem main (r : ℝ) :
    (∃ z, Admissible z ∧ f z = r) ↔ r ∈ Set.Ioc (√13 / 2) (4 * √3 / 3) := by
  sorry

end NyushiMath.Jikei.Y2025.Medicine.Problem04
