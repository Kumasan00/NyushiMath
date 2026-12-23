module

public import Mathlib

/-!
# 電気通信大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.Science.Problem01

open MeasureTheory Set Real

/-- f(x) = 3 sin 2x + 2 sin 3x。 -/
noncomputable def f (x : ℝ) : ℝ := 3 * sin (2 * x) + 2 * sin (3 * x)

/-- (1) 0 < x < π の範囲で f(x) が極大値をとる x は x₁ = π/5 だけ，極小値をとる x は
x₂ = 3π/5 だけである。 -/
theorem part1 :
    {x | x ∈ Ioo 0 π ∧ IsLocalMax f x} = {π / 5} ∧
      {x | x ∈ Ioo 0 π ∧ IsLocalMin f x} = {3 * π / 5} := by
  sorry

/-- 0 < x < π の範囲で f(x) = 0 を満たす x が存在する。 -/
theorem exists_alpha : ∃ α ∈ Ioo 0 π, f α = 0 := by
  sorry

/-- (2) 0 < x < π の範囲で f(x) = 0 を満たす x の値を α とすると，cos α = 1/4。 -/
theorem part2 (α : ℝ) (hα : α ∈ Ioo 0 π) (hfα : f α = 0) : cos α = 1 / 4 := by
  sorry

/-- (3) 0 < x < π の範囲で曲線 y = f(x) と y = 3 sin 2x の交点のうち x 座標が最も小さいものの
x 座標は β = π/3。 -/
theorem part3 : IsLeast {x | x ∈ Ioo 0 π ∧ f x = 3 * sin (2 * x)} (π / 3) := by
  sorry

/-- (4) I = ∫₀^β sin 2x sin 3x dx = 3√3/10（(3) の答え β = π/3 を代入）。 -/
theorem part4 : ∫ x in 0..π / 3, sin (2 * x) * sin (3 * x) = 3 * √3 / 10 := by
  sorry

/-- 0 ≤ x ≤ β の範囲で曲線 y = f(x) と y = 3 sin 2x で囲まれた領域 D（(3) の答え β = π/3 を
代入）：0 ≤ x ≤ π/3 の範囲で，y = 3 sin 2x と y = f(x) の間にある点全体。 -/
def D : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 (π / 3) ∧ p.2 ∈ uIcc (3 * sin (2 * p.1)) (f p.1)}

/-- D を x 軸のまわりに1回転してできる立体：D の点 (x, y) を x 軸のまわりに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- (5) D を x 軸のまわりに1回転してできる立体の体積は V = π(2π/3 + 18√3/5)。 -/
theorem part5 : (volume solid).toReal = π * (2 * π / 3 + 18 * √3 / 5) := by
  sorry

end NyushiMath.UEC.Y2026.Science.Problem01
