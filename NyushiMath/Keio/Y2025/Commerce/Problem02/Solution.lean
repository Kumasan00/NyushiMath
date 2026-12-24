module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 商学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Commerce/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Commerce.Problem02

open Affine MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C₁: y = 1/x（x > 0）。 -/
def C₁ : Set Plane := {X | 0 < X 0 ∧ X 1 = 1 / X 0}

/-- 曲線 C₂: y = -1/x（x < 0）。 -/
def C₂ : Set Plane := {X | X 0 < 0 ∧ X 1 = -1 / X 0}

/-- 設定：P は C₁ 上の点，Q は C₂ 上の点で，OP ⊥ OQ（O は原点）。P の x 座標は a。 -/
def Setting (a : ℝ) (P Q : Plane) : Prop :=
  P ∈ C₁ ∧ Q ∈ C₂ ∧ inner ℝ (P -ᵥ 0) (Q -ᵥ 0) = 0 ∧ P 0 = a

/-- x 軸：原点 O と点 (1, 0) を通る直線。 -/
noncomputable def xAxis : AffineSubspace ℝ Plane := line[ℝ, 0, !₂[1, 0]]

/-- 直線 ℓ：線分 PQ の中点と O を通る直線（中点は O と異なる。`midpoint_ne_zero`）。 -/
noncomputable def ℓ (P Q : Plane) : AffineSubspace ℝ Plane := line[ℝ, midpoint ℝ P Q, 0]

/-- 直線 l の傾きが m：l はある実数 c について直線 y = mx + c。 -/
def HasSlope (l : AffineSubspace ℝ Plane) (m : ℝ) : Prop :=
  ∃ c : ℝ, (l : Set Plane) = {X | X 1 = m * X 0 + c}

/-- 方向ベクトルが u，v の 2 直線のなす角（0 以上 π/2 以下）：u，v のなす角 θ（0 ≦ θ ≦ π）を，
π/2 を超えるときは π - θ に折り返したもの。 -/
noncomputable def lineAngle (u v : Plane) : ℝ :=
  min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)

/-- 放物線 y = -x² + k。 -/
def parabola (k : ℝ) : Set Plane := {X | X 1 = -X 0 ^ 2 + k}

/-- どの a > 0 についても，設定をみたす点 P，Q が存在する。 -/
theorem exists_setting {a : ℝ} (ha : 0 < a) : ∃ P Q : Plane, Setting a P Q := by
  sorry

/-- 線分 PQ の中点は O と異なる（直線 ℓ が定まる）。 -/
theorem midpoint_ne_zero {a : ℝ} {P Q : Plane} (h : Setting a P Q) : midpoint ℝ P Q ≠ 0 := by
  sorry

/-- PQ と x 軸が平行になるのは a = 1 のときだけである（(イ) の仮定は a ≠ 1 のときにみたされる）。 -/
theorem parallel_xAxis_iff {a : ℝ} {P Q : Plane} (h : Setting a P Q) :
    line[ℝ, P, Q] ∥ xAxis ↔ a = 1 := by
  sorry

/-- a > 1 のとき，ℓ と C₁ の交点 R がただ 1 つ存在する。 -/
theorem existsUnique_R {a : ℝ} {P Q : Plane} (ha : 1 < a) (h : Setting a P Q) :
    ∃! R : Plane, R ∈ (ℓ P Q : Set Plane) ∩ C₁ := by
  sorry

/-- a > 1 で，OP と x 軸がなす角が 15° であるような設定が存在する。 -/
theorem exists_setting_lineAngle :
    ∃ (a : ℝ) (P Q : Plane), 1 < a ∧ Setting a P Q ∧
      lineAngle (P -ᵥ 0) !₂[1, 0] = π / 12 := by
  sorry

/-- (i) (ア) △OPQ の面積は (a² + 1/a²)/2，(イ) PQ と x 軸が平行でないとき，ℓ の傾きは
(a² + 1)/(a² - 1)。 -/
theorem part1 {a : ℝ} {P Q : Plane} (h : Setting a P Q) :
    (volume (convexHull ℝ {0, P, Q})).toReal = 1 / 2 * (a ^ 2 + 1 / a ^ 2) ∧
      (¬ line[ℝ, P, Q] ∥ xAxis → HasSlope (ℓ P Q) ((a ^ 2 + 1) / (a ^ 2 - 1))) := by
  sorry

/-- (ii) a > 1 のとき，ℓ と C₁ の交点 R の x 座標は (ウ) √((a² - 1)/(a² + 1)) で，
OP と x 軸がなす角が 15° のときは (エ) 3^(-1/4)。 -/
theorem part2 {a : ℝ} {P Q R : Plane} (ha : 1 < a) (h : Setting a P Q)
    (hR : R ∈ (ℓ P Q : Set Plane) ∩ C₁) :
    R 0 = √((a ^ 2 - 1) / (a ^ 2 + 1)) ∧
      (lineAngle (P -ᵥ 0) !₂[1, 0] = π / 12 → R 0 = 3 ^ (-1 / 4 : ℝ)) := by
  sorry

/-- (iii) (オ) 放物線 y = -x² + k と C₁ の共有点が 1 個になるのは，k = 2^(-2/3)·3 のとき。 -/
theorem part3 (k : ℝ) : (parabola k ∩ C₁).encard = 1 ↔ k = 2 ^ (-2 / 3 : ℝ) * 3 := by
  sorry

end NyushiMath.Keio.Y2025.Commerce.Problem02
