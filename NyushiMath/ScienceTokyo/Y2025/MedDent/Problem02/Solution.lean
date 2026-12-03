module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 医学科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/MedDent/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.MedDent.Problem02

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O(0, 0), A(2, 4), B(3, 7)。 -/
noncomputable def O : Plane := !₂[0, 0]
@[inherit_doc O] noncomputable def A : Plane := !₂[2, 4]
@[inherit_doc O] noncomputable def B : Plane := !₂[3, 7]

/-- L：OP→ = m OA→ + n OB→ となる整数 m, n が存在するような点 P 全体の集合。 -/
def L : Set Plane := {P | ∃ m n : ℤ, P - O = (m : ℝ) • (A - O) + (n : ℝ) • (B - O)}

/-- 点 P₁(1, 1), P₂(2, 1), P₃(3, 1)。 -/
noncomputable def P₁ : Plane := !₂[1, 1]
@[inherit_doc P₁] noncomputable def P₂ : Plane := !₂[2, 1]
@[inherit_doc P₁] noncomputable def P₃ : Plane := !₂[3, 1]

/-- (3) の条件：A', B' は L の要素で，L の任意の要素 P に対して OP→ = m' OA'→ + n' OB'→
となる整数 m', n' が存在する。 -/
def Cond3 (A' B' : Plane) : Prop :=
  A' ∈ L ∧ B' ∈ L ∧
    ∀ P ∈ L, ∃ m' n' : ℤ, P - O = (m' : ℝ) • (A' - O) + (n' : ℝ) • (B' - O)

/-- M：任意の L の要素 P に対して内積 OP→ · OQ→ が整数となるような点 Q 全体の集合。 -/
def M : Set Plane := {Q | ∀ P ∈ L, ∃ k : ℤ, inner ℝ (P - O) (Q - O) = k}

/-- (1) P₁ は L に属し，P₂ は L に属さず，P₃ は L に属する。 -/
theorem part1 : P₁ ∈ L ∧ P₂ ∉ L ∧ P₃ ∈ L := by
  sorry

/-- (2) L に属する点のうち x 軸上にあるものは (2k, 0)（k は整数）の全体。 -/
theorem part2 : {P | P ∈ L ∧ P 1 = 0} = {P | ∃ k : ℤ, P = !₂[2 * (k : ℝ), 0]} := by
  sorry

/-- (3) |OA'→| + |OB'→| の最小値は 2√2。 -/
theorem part3 :
    IsLeast ((fun X : Plane × Plane ↦ ‖X.1 - O‖ + ‖X.2 - O‖) '' {X | Cond3 X.1 X.2})
      (2 * √2) := by
  sorry

/-- (4) M の要素のうち x 座標，y 座標の絶対値がともに 1 以下であるものは (0, 0), (±1, 0),
(0, ±1), (±1, ±1), (±1/2, ±1/2)（複号任意）の 13 点。 -/
theorem part4 :
    {Q | Q ∈ M ∧ |Q 0| ≤ 1 ∧ |Q 1| ≤ 1} =
      {!₂[0, 0], !₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1],
        !₂[1, 1], !₂[1, -1], !₂[-1, 1], !₂[-1, -1],
        !₂[1 / 2, 1 / 2], !₂[1 / 2, -1 / 2], !₂[-1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2]} := by
  sorry

end NyushiMath.ScienceTokyo.Y2025.MedDent.Problem02
