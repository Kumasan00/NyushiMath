module

public import Mathlib

/-!
# 千葉大学 2025年度入試 後期 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2025/LateScience/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2025.LateScience.Problem03

open Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- C の式：y = x²/2。 -/
noncomputable def f (x : ℝ) : ℝ := x ^ 2 / 2

/-- グラフ C: y = x²/2。 -/
def C : Set Plane := {X | X 1 = f (X 0)}

/-- 点 B における C の接線：B を通り，方向ベクトルが (1, f'(B の x 座標)) の直線。 -/
noncomputable def tangent (B : Plane) : AffineSubspace ℝ Plane :=
  AffineSubspace.mk' B (ℝ ∙ !₂[1, deriv f (B 0)])

/-- 直線 ℓ が点 B で C と垂直に交わる（問題文の定義）：B は C 上の点で，ℓ は B を通り，
B における C の接線と ℓ が垂直。 -/
def MeetsPerpAt (ℓ : AffineSubspace ℝ Plane) (B : Plane) : Prop :=
  B ∈ C ∧ B ∈ ℓ ∧ ℓ.direction ⟂ (tangent B).direction

/-- 方向ベクトルが u, v の2直線のなす角（0 以上 π/2 以下）：u, v のなす角 θ（0 ≤ θ ≤ π）を，
π/2 を超えるときは π - θ に折り返したもの。 -/
noncomputable def lineAngle (u v : Plane) : ℝ :=
  min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)

/-- (1) b ≤ 1 ならば，A(a, b) を通りある点で C と垂直に交わる直線は，ただ1本である。 -/
theorem part1 (a b : ℝ) (hb : b ≤ 1) :
    ∃! ℓ : AffineSubspace ℝ Plane,
      Module.finrank ℝ ℓ.direction = 1 ∧ !₂[a, b] ∈ ℓ ∧ ∃ B, MeetsPerpAt ℓ B := by
  sorry

/-- (2) の対象：次の3条件を満たす点 P(p, p²/2)，Q(q, q²/2) が存在するような点 A 全体
（直線 AP，AQ が定まるよう A ≠ P，A ≠ Q とする）。
直線 AP，AQ はそれぞれ P，Q で C と垂直に交わる；直線 AP，AQ のなす角は 45°；p + q = 1。 -/
def points : Set Plane :=
  {A | ∃ p q : ℝ, ∃ P Q : Plane, P = !₂[p, p ^ 2 / 2] ∧ Q = !₂[q, q ^ 2 / 2] ∧
    A ≠ P ∧ A ≠ Q ∧
    MeetsPerpAt line[ℝ, A, P] P ∧ MeetsPerpAt line[ℝ, A, Q] Q ∧
    lineAngle (P -ᵥ A) (Q -ᵥ A) = π / 4 ∧ p + q = 1}

/-- (2) 条件を満たす点 A は (0, 3/2) だけ。 -/
theorem part2 : points = {!₂[0, 3 / 2]} := by
  sorry

end NyushiMath.Chiba.Y2025.LateScience.Problem03
