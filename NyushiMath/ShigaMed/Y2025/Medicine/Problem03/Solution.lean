module

public import Mathlib

/-!
# 滋賀医科大学 2025年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2025/Medicine/Problem03/README.md)

実数の組 (a, b) を `ℝ × ℝ` の点 (a, b) と同一視して図示する。
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2025.Medicine.Problem03

open Affine

/-- xy 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C の式：f(x) = ax³ + bx。 -/
def f (a b x : ℝ) : ℝ := a * x ^ 3 + b * x

/-- 曲線 C 上の点 (t, f(t)) における C の接線：その点を通り，方向ベクトルが (1, f'(t)) の直線。 -/
noncomputable def tangent (a b t : ℝ) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' !₂[t, f a b t] (ℝ ∙ !₂[1, deriv (f a b) t])

/-- 直線 ℓ が C の接線である：ℓ は C 上のある点における C の接線。 -/
def IsTangent (a b : ℝ) (ℓ : AffineSubspace ℝ Plane) : Prop := ∃ t, ℓ = tangent a b t

/-- △PQR が正三角形：3辺の長さが等しく，三角形なので辺の長さは正（このとき3点は相異なり，
同一直線上にない）。 -/
def IsEquilateral (P Q R : Plane) : Prop :=
  0 < dist P Q ∧ dist P Q = dist Q R ∧ dist Q R = dist R P

/-- 3本の直線 ℓ₁，ℓ₂，ℓ₃ が正三角形を囲む（問題文の定義）：ある正三角形 PQR の各辺を延長してできる
3直線 PQ，QR，RP になっている。 -/
def EncloseEquilateral (ℓ₁ ℓ₂ ℓ₃ : AffineSubspace ℝ Plane) : Prop :=
  ∃ P Q R, IsEquilateral P Q R ∧ ℓ₁ = line[ℝ, P, Q] ∧ ℓ₂ = line[ℝ, Q, R] ∧ ℓ₃ = line[ℝ, R, P]

/-- (2) の対象：ある2本の C の接線が垂直になるような (a, b) の範囲（a ≠ 0）。 -/
def perpRegion : Set (ℝ × ℝ) :=
  {(a, b) : ℝ × ℝ | a ≠ 0 ∧ ∃ ℓ₁ ℓ₂, IsTangent a b ℓ₁ ∧ IsTangent a b ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
    ℓ₁.direction ⟂ ℓ₂.direction}

/-- (3) の対象：ある3本の C の接線が正三角形を囲むような (a, b) の範囲（a ≠ 0）。 -/
def equilateralRegion : Set (ℝ × ℝ) :=
  {(a, b) : ℝ × ℝ | a ≠ 0 ∧ ∃ ℓ₁ ℓ₂ ℓ₃, IsTangent a b ℓ₁ ∧ IsTangent a b ℓ₂ ∧
    IsTangent a b ℓ₃ ∧ EncloseEquilateral ℓ₁ ℓ₂ ℓ₃}

/-- (1) C の接線のうち，原点を通るものは 1 本。 -/
theorem part1 {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    {ℓ | IsTangent a b ℓ ∧ !₂[0, 0] ∈ ℓ}.encard = 1 := by
  sorry

/-- (2) ある2本の C の接線が垂直になるような (a, b) の範囲は，ab 平面の第2象限 a < 0，b > 0 と
第4象限 a > 0，b < 0（両座標軸は含まない）。 -/
theorem part2 : perpRegion = {(a, b) | (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)} := by
  sorry

/-- (3) ある3本の C の接線が正三角形を囲むような (a, b) の範囲は，a < 0 かつ b > √3/3 の部分と，
a > 0 かつ b < -√3/3 の部分（境界は含まない）。 -/
theorem part3 :
    equilateralRegion = {(a, b) | (a < 0 ∧ √3 / 3 < b) ∨ (0 < a ∧ b < -(√3 / 3))} := by
  sorry

end NyushiMath.ShigaMed.Y2025.Medicine.Problem03
