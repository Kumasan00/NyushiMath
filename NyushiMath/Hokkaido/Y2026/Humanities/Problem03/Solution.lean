module

public import Mathlib

/-!
# 北海道大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Humanities.Problem03

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(0, 1, 0)。 -/
def A : Space := !₂[0, 1, 0]

/-- 点 B(0, 1, 2)。 -/
def B : Space := !₂[0, 1, 2]

/-- 点 C(-1, 0, -2)。 -/
def C : Space := !₂[-1, 0, -2]

/-- 3 点 A, B, C を通る平面。 -/
noncomputable def plane : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 平面上の点 H に対し，AH→ = s AB→ + t AC→ を満たす実数 s, t が存在する。 -/
theorem exists_coeff {H : Space} (hH : H ∈ plane) :
    ∃ s t : ℝ, H - A = s • (B - A) + t • (C - A) := by
  sorry

/-- (1) 平面上の点 H が AH→ = s AB→ + t AC→ を満たすとき，H の座標は (-t, 1 - t, 2s - 2t)。 -/
theorem part1 (s t : ℝ) (H : Space) (hH : H ∈ plane)
    (h : H - A = s • (B - A) + t • (C - A)) :
    H = !₂[-t, 1 - t, 2 * s - 2 * t] := by
  sorry

/-- (2) 平面上の点 H について，平面と直線 OH が直交するのは H = (-1/2, 1/2, 0) のときに限る。 -/
theorem part2 (H : Space) :
    H ∈ plane ∧ line[ℝ, O, H].direction ⟂ plane.direction ↔ H = !₂[-1 / 2, 1 / 2, 0] := by
  sorry

/-- (3) 四面体 OABC（4 点 O, A, B, C の凸包）の体積は 1/3。 -/
theorem part3 : (volume (convexHull ℝ ({O, A, B, C} : Set Space))).toReal = 1 / 3 := by
  sorry

end NyushiMath.Hokkaido.Y2026.Humanities.Problem03
