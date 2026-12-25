module

public import Mathlib

/-!
# 大阪医科薬科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2025/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2025.Medicine.Problem02

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- ベクトル m→ = (-6, 2, 5)。 -/
noncomputable def m : Space := !₂[-6, 2, 5]

/-- 原点を通り，ベクトル m→ に平行な直線 ℓ。 -/
def ℓ : Set Space := {X | ∃ t : ℝ, X = t • m}

/-- 点 A(-10, 0, 14)。 -/
noncomputable def A : Space := !₂[-10, 0, 14]

/-- 点 B(8, -1, -3)。 -/
noncomputable def B : Space := !₂[8, -1, -3]

/-- H は点 P から直線 ℓ におろした垂線と ℓ との交点：H は ℓ 上にあり，PH→ ⊥ m→。 -/
def IsFoot (P H : Space) : Prop := H ∈ ℓ ∧ inner ℝ (H - P) m = 0

/-- 点 P から直線 ℓ におろした垂線と ℓ との交点がただ1つ存在する。 -/
theorem existsUnique_isFoot (P : Space) : ∃! H, IsFoot P H := by
  sorry

/-- (1) C(-12, 4, 10)，D(6, -2, -5) で，|AC→| = 6，|BD→| = 3。 -/
theorem part1 {C D : Space} (hC : IsFoot A C) (hD : IsFoot B D) :
    C = !₂[-12, 4, 10] ∧ D = !₂[6, -2, -5] ∧ ‖C - A‖ = 6 ∧ ‖D - B‖ = 3 := by
  sorry

/-- (2) 4点 A，B，C，D は同一平面上にない。 -/
theorem part2 {C D : Space} (hC : IsFoot A C) (hD : IsFoot B D) :
    ¬ Coplanar ℝ ({A, B, C, D} : Set Space) := by
  sorry

/-- (3) の線分の長さの和 AP + BP。 -/
noncomputable def distSum (P : Space) : ℝ := dist A P + dist B P

/-- (3) の対象：P が ℓ 上を動くとき，AP + BP を最小にする点 P 全体。 -/
def minimizers : Set Space := {P | P ∈ ℓ ∧ IsLeast (distSum '' ℓ) (distSum P)}

/-- (3) AP + BP の最小値は 3√74 で，そのときの点 P は (0, 0, 0) だけである。 -/
theorem part3 : IsLeast (distSum '' ℓ) (3 * √74) ∧ minimizers = {!₂[0, 0, 0]} := by
  sorry

end NyushiMath.OMPU.Y2025.Medicine.Problem02
