module

public import Mathlib

/-!
# 電気通信大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.UEC.Y2025.LateScience.Problem02

open MeasureTheory Set

/-- f(t) = log(1 + |1 - t²|)。 -/
noncomputable def f (t : ℝ) : ℝ := Real.log (1 + |1 - t ^ 2|)

/-- g(t) = (1/3) t (4 - t²)。 -/
noncomputable def g (t : ℝ) : ℝ := 1 / 3 * t * (4 - t ^ 2)

/-- 媒介変数 t に対応する点 (f(t), g(t))。 -/
noncomputable def P (t : ℝ) : ℝ × ℝ := (f t, g t)

/-- 曲線 C：点 (f(t), g(t))（-2 ≤ t ≤ 2）全体。 -/
noncomputable def C : Set (ℝ × ℝ) := P '' Icc (-2) 2

/-- C₁：C の 0 ≤ t ≤ 1 に対応する部分。 -/
noncomputable def C₁ : Set (ℝ × ℝ) := P '' Icc 0 1

/-- C₂：C の 1 ≤ t ≤ 2 に対応する部分。 -/
noncomputable def C₂ : Set (ℝ × ℝ) := P '' Icc 1 2

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

/-- 集合 S で囲まれた部分：S 上にない点のうち，S を横切らずに行ける範囲（Sᶜ の連結成分）が
有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def enclosed (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)}

/-- D₁：曲線 C₁ と x 軸および y 軸で囲まれた部分。 -/
noncomputable def D₁ : Set (ℝ × ℝ) := enclosed (C₁ ∪ xAxis ∪ yAxis)

/-- D₂：曲線 C₂ と x 軸および y 軸で囲まれた部分。 -/
noncomputable def D₂ : Set (ℝ × ℝ) := enclosed (C₂ ∪ xAxis ∪ yAxis)

/-- E：曲線 C で囲まれた部分。 -/
noncomputable def E : Set (ℝ × ℝ) := enclosed C

/-- (1) の条件 0 ≤ α < 1，1 < β ≤ 2，f(α) = f(β) を満たす α，β は存在する（α = 0，β = √2）。 -/
theorem exists_alpha_beta : ∃ α β : ℝ, 0 ≤ α ∧ α < 1 ∧ 1 < β ∧ β ≤ 2 ∧ f α = f β := by
  sorry

/-- (1) 0 ≤ α < 1，1 < β ≤ 2，f(α) = f(β) のとき，α² + β² = 2。 -/
theorem part1 (α β : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hf : f α = f β) : α ^ 2 + β ^ 2 = 2 := by
  sorry

/-- (2) γ = β - α とおくと，3{g(β) - g(α)} = γ + γ³/2。 -/
theorem part2 (α β : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₁ : 1 < β) (hβ₂ : β ≤ 2)
    (hf : f α = f β) : 3 * (g β - g α) = (β - α) + (β - α) ^ 3 / 2 := by
  sorry

/-- (3) C₁ と C₂ は点 (f(1), g(1)) 以外に共有点をもたない。 -/
theorem part3 : C₁ ∩ C₂ ⊆ {(f 1, g 1)} := by
  sorry

/-- (4) D₁ の面積は S₁ = (4√2/3) log(1 + √2) - 10/9。 -/
theorem part4 :
    (volume D₁).toReal = 4 * √2 / 3 * Real.log (1 + √2) - 10 / 9 := by
  sorry

/-- (5) D₂ の面積は S₂ = 10/9。 -/
theorem part5 : (volume D₂).toReal = 10 / 9 := by
  sorry

/-- (6) E の面積は T = 40/9 - (8√2/3) log(1 + √2)。 -/
theorem part6 :
    (volume E).toReal = 40 / 9 - 8 * √2 / 3 * Real.log (1 + √2) := by
  sorry

end NyushiMath.UEC.Y2025.LateScience.Problem02
