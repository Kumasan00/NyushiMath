module

public import Mathlib

/-!
# 筑波大学 2025年度入試 文理共通 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem04

open Complex Real

/-- 方程式 |z - a²i| = a|z - i| を満たす点 z が表す図形 C。 -/
def C (a : ℝ) : Set ℂ := {z | ‖z - a ^ 2 * I‖ = a * ‖z - I‖}

/-- θ は z の偏角（0 ≤ θ < 2π）：z = |z|e^{iθ}（= |z|(cos θ + i sin θ)）。 -/
def IsArg (z : ℂ) (θ : ℝ) : Prop :=
  θ ∈ Set.Ico 0 (2 * π) ∧ z = ‖z‖ * Complex.exp (θ * I)

/-- w = z - 1/z。 -/
noncomputable def w (z : ℂ) : ℂ := z - 1 / z

/-- (1) C は原点 O を中心とする半径 a の円である。 -/
theorem part1 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) : C a = Metric.sphere 0 a := by
  sorry

/-- C 上の点 z は，0 ≤ θ < 2π を満たす偏角 θ をもつ。 -/
theorem exists_isArg {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} (hz : z ∈ C a) :
    ∃ θ, IsArg z θ := by
  sorry

/-- (2) C 上の点 z の偏角を θ とすると，|w - 2i|² = (a + 1/a - 2 sin θ)²。 -/
theorem part2 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) {z : ℂ} {θ : ℝ} (hz : z ∈ C a)
    (hθ : IsArg z θ) :
    ‖w z - 2 * I‖ ^ 2 = (a + 1 / a - 2 * Real.sin θ) ^ 2 := by
  sorry

/-- (3) |w - 2i| + |w + 2i| は C 上の点 z の位置によらない定数である。 -/
theorem part3 {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) :
    ∃ k : ℝ, ∀ z ∈ C a, ‖w z - 2 * I‖ + ‖w z + 2 * I‖ = k := by
  sorry

end NyushiMath.Tsukuba.Y2025.General.Problem04
