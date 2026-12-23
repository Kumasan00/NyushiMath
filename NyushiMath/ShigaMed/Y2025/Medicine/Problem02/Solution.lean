module

public import Mathlib

/-!
# 滋賀医科大学 2025年度入試 医学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2025/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2025.Medicine.Problem02

open MeasureTheory EuclideanGeometry Real

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O。 -/
def O : Plane := !₂[0, 0]

/-- 点 A(1, 0)。 -/
def A : Plane := !₂[1, 0]

/-- 点 B の条件：第1象限にあり，x 座標が 1，OB = 2。 -/
def IsB (B : Plane) : Prop := (0 < B 0 ∧ 0 < B 1) ∧ B 0 = 1 ∧ dist O B = 2

/-- 点 Q の条件：直線 OP 上にあり，x 座標が 1 以下，PQ = 2。 -/
def IsQ (P Q : Plane) : Prop := Q ∈ line[ℝ, O, P] ∧ Q 0 ≤ 1 ∧ dist P Q = 2

/-- 問題の設定：点 B と，線分 AB 上の点 P があり，∠AOP = θ
（`∠` の値は 0 以上 π 以下なので，0 ≦ θ ≦ π はこの条件に含まれる）。 -/
def Setting (θ : ℝ) (B P : Plane) : Prop := IsB B ∧ P ∈ segment ℝ A B ∧ ∠ A O P = θ

/-- Q の軌跡 L：P が線分 AB 上を動くときの点 Q 全体。 -/
def L (B : Plane) : Set Plane := {Q | ∃ P ∈ segment ℝ A B, IsQ P Q}

/-- (3) の対象：L 上で y 座標が最小となる点全体。 -/
def lowest (B : Plane) : Set Plane := {Q ∈ L B | ∀ R ∈ L B, Q 1 ≤ R 1}

/-- x 軸。 -/
def xAxis : Set Plane := {p | p 1 = 0}

/-- L と x 軸で囲まれた部分：L 上にも x 軸上にもない点のうち，L と x 軸の和集合の補集合で属する
連結成分が有界なもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (B : Plane) : Set Plane :=
  closure {p | p ∉ L B ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (L B ∪ xAxis)ᶜ p)}

/-- 点 B の条件を満たす点が存在する。 -/
theorem exists_isB : ∃ B, IsB B := by
  sorry

/-- P が線分 AB 上のどこにあっても，点 Q の条件を満たす点が存在する。 -/
theorem exists_isQ {B P : Plane} (hB : IsB B) (hP : P ∈ segment ℝ A B) : ∃ Q, IsQ P Q := by
  sorry

/-- (1) OP = 1/cos θ。 -/
theorem part1 (θ : ℝ) (B P : Plane) (h : Setting θ B P) : dist O P = 1 / cos θ := by
  sorry

/-- (2) Q の座標は (1 - 2cos θ, tan θ - 2sin θ)。 -/
theorem part2 (θ : ℝ) (B P Q : Plane) (h : Setting θ B P) (hQ : IsQ P Q) :
    Q = !₂[1 - 2 * cos θ, tan θ - 2 * sin θ] := by
  sorry

/-- (3) L 上で y 座標が最小となる点はただ1つで，その座標は
(1 - 2^{2/3}, -(2^{2/3} - 1)^{3/2})。 -/
theorem part3 (B : Plane) (hB : IsB B) :
    lowest B =
      {!₂[1 - 2 ^ (2 / 3 : ℝ), -((2 : ℝ) ^ (2 / 3 : ℝ) - 1) ^ (3 / 2 : ℝ)]} := by
  sorry

/-- (4) L と x 軸で囲まれた部分の面積は -2log(2 + √3) + √3/2 + 2π/3。 -/
theorem part4 (B : Plane) (hB : IsB B) :
    (volume (region B)).toReal = -2 * log (2 + √3) + √3 / 2 + 2 * π / 3 := by
  sorry

end NyushiMath.ShigaMed.Y2025.Medicine.Problem02
