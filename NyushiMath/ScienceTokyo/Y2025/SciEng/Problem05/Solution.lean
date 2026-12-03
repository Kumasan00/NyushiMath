module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 理工学系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem05

open Filter Topology

/-- 関数 f(t) = (t² - 1)/t³（t ≠ 0 で考える）。 -/
noncomputable def f (t : ℝ) : ℝ := (t ^ 2 - 1) / t ^ 3

/-- (1) f は t < -√3, t > √3 で減少，-√3 < t < 0, 0 < t < √3 で増加し，t = -√3 で極小値
-2√3/9，t = √3 で極大値 2√3/9 をとり，f(±1) = 0，t → ±∞ で 0 に収束，t → -0 で +∞，
t → +0 で -∞ に発散する。 -/
theorem part1 :
    StrictAntiOn f (Set.Iio (-Real.sqrt 3)) ∧ StrictMonoOn f (Set.Ioo (-Real.sqrt 3) 0) ∧
      StrictMonoOn f (Set.Ioo 0 (Real.sqrt 3)) ∧ StrictAntiOn f (Set.Ioi (Real.sqrt 3)) ∧
      IsLocalMin f (-Real.sqrt 3) ∧ f (-Real.sqrt 3) = -(2 * Real.sqrt 3 / 9) ∧
      IsLocalMax f (Real.sqrt 3) ∧ f (Real.sqrt 3) = 2 * Real.sqrt 3 / 9 ∧
      f 1 = 0 ∧ f (-1) = 0 ∧
      Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧
      Tendsto f (𝓝[<] 0) atTop ∧ Tendsto f (𝓝[>] 0) atBot := by
  sorry

/-- 条件：x < y < z，xyz ≠ 0，x³y² - x³ = x²y³ - y³，y³z² - y³ = y²z³ - z³。 -/
def Cond (x y z : ℝ) : Prop :=
  x < y ∧ y < z ∧ x * y * z ≠ 0 ∧ x ^ 3 * y ^ 2 - x ^ 3 = x ^ 2 * y ^ 3 - y ^ 3 ∧
    y ^ 3 * z ^ 2 - y ^ 3 = y ^ 2 * z ^ 3 - z ^ 3

/-- (2) x の取り得る値の範囲は x < -√3，-1 < x < -√3/2。 -/
theorem part2 (a : ℝ) :
    (∃ x y z, Cond x y z ∧ x = a) ↔
      a ∈ Set.Iio (-Real.sqrt 3) ∪ Set.Ioo (-1) (-(Real.sqrt 3 / 2)) := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem05
