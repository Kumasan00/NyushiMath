module

public import Mathlib

/-!
# 筑波大学 2025年度入試 文理共通 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2025/General/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2025.General.Problem03

open EuclideanGeometry MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 円 C：(x - 1)² + (y - 1)² = 1。 -/
def C : Set Plane := {X | (X 0 - 1) ^ 2 + (X 1 - 1) ^ 2 = 1}

/-- 点 A(2a, 0)。 -/
noncomputable def A (a : ℝ) : Plane := !₂[2 * a, 0]

/-- 点 B(-a, 0)。 -/
noncomputable def B (a : ℝ) : Plane := !₂[-a, 0]

/-- x 軸。 -/
def xAxis : Set Plane := {X | X 1 = 0}

/-- 直線 ℓ は点 P を通る円 C の接線：ℓ は P を通る直線で，C との共有点がただ1つ。 -/
def IsTangentThrough (P : Plane) (ℓ : AffineSubspace ℝ Plane) : Prop :=
  Module.finrank ℝ ℓ.direction = 1 ∧ P ∈ ℓ ∧ ((ℓ : Set Plane) ∩ C).encard = 1

/-- 直線 ℓ の傾きが m：ℓ はある実数 c について直線 y = mx + c。 -/
def HasSlope (ℓ : AffineSubspace ℝ Plane) (m : ℝ) : Prop :=
  ∃ c, (ℓ : Set Plane) = {X | X 1 = m * X 0 + c}

/-- ℓ₁ は点 A を通る円 C の接線のうち傾きが小さい方：ℓ₁ は A を通る C の接線で，傾き m をもち，
A を通る C の接線で ℓ₁ と異なるものはどれも m より大きい傾きをもつ。 -/
def IsL1 (a : ℝ) (ℓ₁ : AffineSubspace ℝ Plane) : Prop :=
  IsTangentThrough (A a) ℓ₁ ∧ ∃ m, HasSlope ℓ₁ m ∧
    ∀ ℓ, IsTangentThrough (A a) ℓ → ℓ ≠ ℓ₁ → ∃ m', HasSlope ℓ m' ∧ m < m'

/-- ℓ₂ は点 B を通る円 C の接線のうち傾きが大きい方：ℓ₂ は B を通る C の接線で，傾き m をもち，
B を通る C の接線で ℓ₂ と異なるものはどれも m より小さい傾きをもつ。 -/
def IsL2 (a : ℝ) (ℓ₂ : AffineSubspace ℝ Plane) : Prop :=
  IsTangentThrough (B a) ℓ₂ ∧ ∃ m, HasSlope ℓ₂ m ∧
    ∀ ℓ, IsTangentThrough (B a) ℓ → ℓ ≠ ℓ₂ → ∃ m', HasSlope ℓ m' ∧ m' < m

/-- 設定：ℓ₁ は A を通る C の接線のうち傾きが小さい方，ℓ₂ は B を通る C の接線のうち傾きが
大きい方，D は ℓ₁ と ℓ₂ の交点。 -/
def Setting (a : ℝ) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (D : Plane) : Prop :=
  IsL1 a ℓ₁ ∧ IsL2 a ℓ₂ ∧ (ℓ₁ : Set Plane) ∩ ℓ₂ = {D}

/-- H は点 D から x 軸へ下ろした垂線と x 軸の交点：H は x 軸上にあり，DH は x 軸（方向ベクトル
(1, 0)）に垂直。 -/
def IsFoot (D H : Plane) : Prop := H ∈ xAxis ∧ inner ℝ (H - D) (!₂[1, 0] : Plane) = 0

/-- 三角形 PQR の面積：3頂点の凸包の面積。 -/
noncomputable def area (P Q R : Plane) : ℝ := (volume (convexHull ℝ {P, Q, R})).toReal

/-- a > 1 のとき，直線 ℓ₁，ℓ₂ と交点 D がとれる。 -/
theorem exists_setting {a : ℝ} (ha : 1 < a) : ∃ ℓ₁ ℓ₂ D, Setting a ℓ₁ ℓ₂ D := by
  sorry

/-- 任意の点 D から x 軸へ垂線を下ろせる。 -/
theorem exists_isFoot (D : Plane) : ∃ H, IsFoot D H := by
  sorry

/-- (1) 直線 ℓ₁ の方程式は y = -(2a - 1)/(2a(a - 1)) · (x - 2a)。 -/
theorem part1 (a : ℝ) (ha : 1 < a) (ℓ₁ : AffineSubspace ℝ Plane) (h : IsL1 a ℓ₁) :
    (ℓ₁ : Set Plane) = {X | X 1 = -(2 * a - 1) / (2 * a * (a - 1)) * (X 0 - 2 * a)} := by
  sorry

/-- (2) △BDH と △ADH の面積の比が 5 : 4 となるのは a = (1 + √5)/2 のときである。 -/
theorem part2 (a : ℝ) (ha : 1 < a) (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (D H : Plane)
    (h : Setting a ℓ₁ ℓ₂ D) (hH : IsFoot D H) :
    4 * area (B a) D H = 5 * area (A a) D H ↔ a = (1 + √5) / 2 := by
  sorry

/-- (3) a = (1 + √5)/2（(2) の答えを代入）のとき，∠ADB = π/2 であり，△ABD の外接円
（3頂点 A，B，D を通る円）の中心は ((1 + √5)/4, 0)，半径は 3(1 + √5)/4。 -/
theorem part3 (ℓ₁ ℓ₂ : AffineSubspace ℝ Plane) (D : Plane)
    (h : Setting ((1 + √5) / 2) ℓ₁ ℓ₂ D) :
    ∠ (A ((1 + √5) / 2)) D (B ((1 + √5) / 2)) = π / 2 ∧
      ∀ (O : Plane) (r : ℝ),
        (dist O (A ((1 + √5) / 2)) = r ∧ dist O (B ((1 + √5) / 2)) = r ∧ dist O D = r) ↔
          O = !₂[(1 + √5) / 4, 0] ∧ r = 3 * (1 + √5) / 4 := by
  sorry

end NyushiMath.Tsukuba.Y2025.General.Problem03
