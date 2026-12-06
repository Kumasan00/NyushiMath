module

public import Mathlib

/-!
# 東北大学 2025年度入試 理系 第6問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem06/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem06

open EuclideanGeometry MeasureTheory Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- K = A₀A₁A₂A₃A₄ が1辺の長さが1の正五角形：へこみのない五角形（各辺を通る直線に関して，
残りの頂点がすべて同じ側にある）で，辺の長さがすべて1，内角の大きさがすべて等しい。
添字は mod 5 で考える。 -/
def IsRegularPentagon (A : Fin 5 → Plane) : Prop :=
  (∀ i j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
      line[ℝ, A i, A (i + 1)].SSameSide (A j) (A k)) ∧
    (∀ i, dist (A i) (A (i + 1)) = 1) ∧
    ∀ i j, ∠ (A (i - 1)) (A i) (A (i + 1)) = ∠ (A (j - 1)) (A j) (A (j + 1))

/-- O は K の外接円の中心：5つの頂点から等距離にある点。 -/
def IsCircumcenter (A : Fin 5 → Plane) (O : Plane) : Prop :=
  ∀ i, dist (A i) O = dist (A 0) O

/-- P：K の周で囲まれた図形（へこみのない五角形の周とその内部，すなわち5頂点の凸包）。 -/
def P (A : Fin 5 → Plane) : Set Plane := convexHull ℝ (Set.range A)

/-- 点 O の周りに角 θ だけ（反時計まわりに）回転させる写像。 -/
noncomputable def rotate (O : Plane) (θ : ℝ) (p : Plane) : Plane :=
  !₂[O 0 + (p 0 - O 0) * cos θ - (p 1 - O 1) * sin θ,
    O 1 + (p 0 - O 0) * sin θ + (p 1 - O 1) * cos θ]

/-- P_θ：P を O の周りに角 θ だけ回転して得られる図形。 -/
noncomputable def Pθ (A : Fin 5 → Plane) (O : Plane) (θ : ℝ) : Set Plane := rotate O θ '' P A

/-- ℓ_θ：P と P_θ の共通部分の周の長さ（共通部分の境界の1次元ハウスドルフ測度）。 -/
noncomputable def ℓ (A : Fin 5 → Plane) (O : Plane) (θ : ℝ) : ℝ :=
  (μH[1] (frontier (P A ∩ Pθ A O θ))).toReal

/-- (1) K の対角線の長さは (1 + √5)/2。 -/
theorem part1 (A : Fin 5 → Plane) (hA : IsRegularPentagon A) (i : Fin 5) :
    dist (A i) (A (i + 2)) = (1 + √5) / 2 := by
  sorry

/-- (2) θ が 0 < θ < 2π/5（0° < θ < 72°）の範囲を動くとき，ℓ_θ の最小値は 2√5。 -/
theorem part2 (A : Fin 5 → Plane) (hA : IsRegularPentagon A) (O : Plane)
    (hO : IsCircumcenter A O) :
    IsLeast (ℓ A O '' Set.Ioo 0 (2 * π / 5)) (2 * √5) := by
  sorry

end NyushiMath.Tohoku.Y2025.Science.Problem06
