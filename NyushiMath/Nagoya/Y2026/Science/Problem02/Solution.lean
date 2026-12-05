module

public import Mathlib

/-!
# 名古屋大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Nagoya/Y2026/Science/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Nagoya.Y2026.Science.Problem02

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(2, 1, 3)。 -/
def A : Space := !₂[2, 1, 3]

/-- 点 B(a + 2, 3, 4)。 -/
def B (a : ℝ) : Space := !₂[a + 2, 3, 4]

/-- 点 C(1, 0, 0)。 -/
def C : Space := !₂[1, 0, 0]

/-- 点 D(-1, 2, 1)。 -/
def D : Space := !₂[-1, 2, 1]

/-- 点 E(-3, 1, 0)。 -/
def E : Space := !₂[-3, 1, 0]

/-- 3 点 A, B, C を含む平面 H（A, B, C で張られるアフィン部分空間）。 -/
noncomputable def H (a : ℝ) : AffineSubspace ℝ Space := affineSpan ℝ {A, B a, C}

/-- A, B, C は同一直線上にない（AB→ = (a, 2, 1) と AC→ = (-1, -1, -3) は平行でない）ので，
どの a に対しても H は平面として1つに定まる。 -/
theorem affineIndependent_ABC (a : ℝ) : AffineIndependent ℝ ![A, B a, C] := by
  sorry

/-- (1) 平面 H が直線 DE と共有点をもつための条件は a ≠ 9/2。 -/
theorem part1 (a : ℝ) : (∃ P, P ∈ H a ∧ P ∈ line[ℝ, D, E]) ↔ a ≠ 9 / 2 := by
  sorry

/-- (2) 平面 H が線分 DE（両端を含む）と共有点をもつための条件は -19/3 ≤ a ≤ -2。 -/
theorem part2 (a : ℝ) : (∃ P, P ∈ H a ∧ P ∈ segment ℝ D E) ↔ a ∈ Set.Icc (-19 / 3) (-2) := by
  sorry

end NyushiMath.Nagoya.Y2026.Science.Problem02
