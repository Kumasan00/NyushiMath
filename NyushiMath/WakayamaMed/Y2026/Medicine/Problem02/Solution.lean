module

public import Mathlib

/-!
# 和歌山県立医科大学 2026年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/WakayamaMed/Y2026/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.WakayamaMed.Y2026.Medicine.Problem02

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 放物線 C：y = (x - 3)²。 -/
def C : Set Plane := {X | X 1 = (X 0 - 3) ^ 2}

/-- 直線 ℓ：y = -x 上の点 P(t, -t)。 -/
noncomputable def P (t : ℝ) : Plane := !₂[t, -t]

/-- 点 Q の条件：C 上の点で，P(t, -t) からの距離が最小となるもの。 -/
def IsQ (t : ℝ) (Q : Plane) : Prop := Q ∈ C ∧ ∀ X ∈ C, dist (P t) Q ≤ dist (P t) X

/-- どの t に対しても，点 Q がただ1つ存在する。 -/
theorem existsUnique_isQ (t : ℝ) : ∃! Q, IsQ t Q := by
  sorry

/-- (1) t = 3 のとき，Q の座標は (3, 0)，線分 PQ の長さは 3 である。 -/
theorem part1 : {Q | IsQ 3 Q} = {!₂[3, 0]} ∧ dist (P 3) !₂[3, 0] = 3 := by
  sorry

/-- (2) t = -3 のとき，Q の座標は (1, 4)，線分 PQ の長さは √17 である。 -/
theorem part2 : {Q | IsQ (-3) Q} = {!₂[1, 4]} ∧ dist (P (-3)) !₂[1, 4] = √17 := by
  sorry

/-- (3) の対象：t を動かすとき，線分 PQ の長さが最小となる P，Q の組 (P, Q) 全体。 -/
def minimizers : Set (Plane × Plane) :=
  {(P₀, Q₀) | ∃ t, P₀ = P t ∧ IsQ t Q₀ ∧ ∀ s Q, IsQ s Q → dist (P t) Q₀ ≤ dist (P s) Q}

/-- (3) 線分 PQ の長さが最小となるのは P(9/8, -9/8)，Q(5/2, 1/4) のときで，そのときの線分 PQ の長さは
11√2/8 である。 -/
theorem part3 :
    minimizers = {(!₂[9 / 8, -9 / 8], !₂[5 / 2, 1 / 4])} ∧
      dist (!₂[9 / 8, -9 / 8] : Plane) !₂[5 / 2, 1 / 4] = 11 * √2 / 8 := by
  sorry

end NyushiMath.WakayamaMed.Y2026.Medicine.Problem02
