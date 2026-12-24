module

public import Mathlib

/-!
# 早稲田大学 2026年度入試 教育学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Education/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Education.Problem04

open MeasureTheory Set Filter Topology Real EuclideanGeometry

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 放物線 y² = x の焦点 F(1/4, 0)。 -/
noncomputable def F : Plane := !₂[1 / 4, 0]

/-- 放物線 y² = x。 -/
def parabola : Set Plane := {X | X 1 ^ 2 = X 0}

/-- 点 P の条件：P(a, b) は放物線 y² = x 上の点で，b > 0，θ = ∠PFO。 -/
def IsP (θ : ℝ) (P : Plane) : Prop := P ∈ parabola ∧ 0 < P 1 ∧ θ = ∠ P F O

/-- 直線 ℓ：点 P と点 F を結ぶ直線。 -/
noncomputable def ell (P : Plane) : Set Plane := line[ℝ, P, F]

/-- 直線 m：点 F と点 O を結ぶ直線。 -/
noncomputable def m : Set Plane := line[ℝ, F, O]

/-- 囲む境界：放物線 y² = x の y ≥ 0 の部分，直線 ℓ，直線 m の和集合。 -/
noncomputable def boundary (P : Plane) : Set Plane := {X ∈ parabola | 0 ≤ X 1} ∪ ell P ∪ m

/-- 放物線 y² = x の y ≥ 0 の部分と直線 ℓ と直線 m により囲まれる部分：境界上にない点のうち，
境界を横切らずに行ける範囲（境界の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
noncomputable def region (P : Plane) : Set Plane :=
  closure {X | X ∉ boundary P ∧ Bornology.IsBounded (connectedComponentIn (boundary P)ᶜ X)}

/-- 囲まれる部分の面積 S。 -/
noncomputable def S (P : Plane) : ℝ := (volume (region P)).toReal

/-- 0 < θ < π の各 θ に対して，条件を満たす点 P がとれる。 -/
theorem exists_isP : ∃ P : ℝ → Plane, ∀ θ ∈ Ioo 0 π, IsP θ (P θ) := by
  sorry

/-- (1) 0 < θ < π の範囲で θ → 0 のとき，S/θ の極限は 1/32。 -/
theorem part1 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ S (P θ) / θ) (𝓝[>] 0) (𝓝 (1 / 32)) := by
  sorry

/-- (2) 0 < θ < π の範囲で θ → π のとき，(π - θ)³S の極限は 1/6。 -/
theorem part2 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ (π - θ) ^ 3 * S (P θ)) (𝓝[<] π) (𝓝 (1 / 6)) := by
  sorry

end NyushiMath.Waseda.Y2026.Education.Problem04
