module

public import Mathlib

/-!
# 北海道大学 2025年度入試 後期 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2025/LateScience/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2025.LateScience.Problem02

open Real

/-- (1) の θ の範囲：π/6 ≤ θ ≤ π/2。 -/
noncomputable def D : Set ℝ := Set.Icc (π / 6) (π / 2)

/-- (1) の関数 f(θ) = -cos θ/(2 sin θ) + cos θ。 -/
noncomputable def f (θ : ℝ) : ℝ := -cos θ / (2 * sin θ) + cos θ

/-- (1) π/6 ≤ θ ≤ π/2 における f の最大値は (1 - 2^(-2/3))^(3/2)，最小値は 0 で，最小値をとる θ は
π/6，π/2。 -/
theorem part1 :
    IsGreatest (f '' D) ((1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ)) ∧ IsLeast (f '' D) 0 ∧
      {θ | θ ∈ D ∧ IsMinOn f D θ} = {π / 6, π / 2} := by
  sorry

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 P(0, a)。 -/
noncomputable def P (a : ℝ) : Plane := !₂[0, a]

/-- 点 Q(b, 0)。 -/
noncomputable def Q (b : ℝ) : Plane := !₂[b, 0]

/-- 条件：a ≥ 1/2，b ≥ 0，かつ線分 PQ の長さが 1。 -/
def Cond (a b : ℝ) : Prop := 1 / 2 ≤ a ∧ 0 ≤ b ∧ dist (P a) (Q b) = 1

/-- 直線 y = 1/2。 -/
def line : Set Plane := {X | X 1 = 1 / 2}

/-- (2) 線分 PQ と直線 y = 1/2 との共有点の x 座標が動く範囲は 0 ≤ x ≤ (1 - 2^(-2/3))^(3/2)。 -/
theorem part2 (x : ℝ) :
    (∃ a b X, Cond a b ∧ X ∈ segment ℝ (P a) (Q b) ∩ line ∧ X 0 = x) ↔
      x ∈ Set.Icc 0 ((1 - 2 ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ)) := by
  sorry

end NyushiMath.Hokkaido.Y2025.LateScience.Problem02
