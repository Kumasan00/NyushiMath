module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 後期 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/LateScience/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.LateScience.Problem01

open Filter Topology Real

/-- 関数 f(x) = ((x + 1)eˣ - 3x + 1)/(eˣ - 3)（x ≠ log 3 で定義。分母 eˣ - 3 は x = log 3 で 0）。 -/
noncomputable def f (x : ℝ) : ℝ := ((x + 1) * exp x - 3 * x + 1) / (exp x - 3)

/-- (1) f は x < 0 と x > log 9 で増加し，0 < x < log 3 と log 3 < x < log 9 で減少する。
定義域 x ≠ log 3 で極大となるのは x = 0 だけで極大値は -1，極小となるのは x = log 9 だけで
極小値は log 9 + 5/3。x → -∞ と x → log 3 - 0 で f(x) → -∞，x → ∞ と x → log 3 + 0 で
f(x) → ∞。 -/
theorem part1 :
    StrictMonoOn f (Set.Iio 0) ∧ StrictMonoOn f (Set.Ioi (log 9)) ∧
      StrictAntiOn f (Set.Ioo 0 (log 3)) ∧ StrictAntiOn f (Set.Ioo (log 3) (log 9)) ∧
      {x | x ≠ log 3 ∧ IsLocalMax f x} = {0} ∧ f 0 = -1 ∧
      {x | x ≠ log 3 ∧ IsLocalMin f x} = {log 9} ∧ f (log 9) = log 9 + 5 / 3 ∧
      Tendsto f atBot atBot ∧ Tendsto f (𝓝[<] (log 3)) atBot ∧
      Tendsto f atTop atTop ∧ Tendsto f (𝓝[>] (log 3)) atTop := by
  sorry

/-- (2) lim_{n→∞} Σ_{k=1}^{n} √((2k + n)/n) · k/(n(n + sin k)) = 2√3/5 + 1/15。 -/
theorem part2 :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        √((2 * (k : ℝ) + n) / n) * ((k : ℝ) / (n * (n + sin k))))
      atTop (𝓝 (2 * √3 / 5 + 1 / 15)) := by
  sorry

end NyushiMath.YNU.Y2026.LateScience.Problem01
