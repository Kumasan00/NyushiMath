module

public import Mathlib

/-!
# 東京科学大学 2026年度入試 理工学系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2026/SciEng/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2026.SciEng.Problem03

open EuclideanGeometry Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 点 A(a, 0)。 -/
noncomputable def A (a : ℝ) : Plane := !₂[a, 0]

/-- 点 B(0, b)。 -/
noncomputable def B (b : ℝ) : Plane := !₂[0, b]

/-- C は AB の中点。 -/
noncomputable def C (a b : ℝ) : Plane := midpoint ℝ (A a) (B b)

/-- P は AC の中点。 -/
noncomputable def P (a b : ℝ) : Plane := midpoint ℝ (A a) (C a b)

/-- Q は △BCO の外心：B, C, O から等距離な点。 -/
def IsCircumcenter (a b : ℝ) (Q : Plane) : Prop :=
  dist Q (B b) = dist Q (C a b) ∧ dist Q (C a b) = dist Q O

/-- (2) の条件：R は 2 点 O, A を通る直線上にあり，∠PRQ = π/2。 -/
def Cond2 (a b : ℝ) (Q R : Plane) : Prop :=
  R ∈ line[ℝ, O, A a] ∧ ∠ (P a b) R Q = π / 2

/-- (3) の条件：△PQR∽△ABO（P↔A, Q↔B, R↔O）と △QPR∽△ABO（Q↔A, P↔B, R↔O）の
少なくとも一方が成り立つ。 -/
def Cond3 (a b : ℝ) (Q R : Plane) : Prop :=
  Similar ![P a b, Q, R] ![A a, B b, O] ∨ Similar ![Q, P a b, R] ![A a, B b, O]

/-- (1) P(3a/4, b/4) であり，△BCO の外心はただ 1 つで Q((a² - b²)/(4a), b/2)。 -/
theorem part1 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    P a b = !₂[3 * a / 4, b / 4] ∧
      ∀ Q, IsCircumcenter a b Q ↔ Q = !₂[(a ^ 2 - b ^ 2) / (4 * a), b / 2] := by
  sorry

/-- (2) 直線 OA 上の点 R で ∠PRQ = π/2 をみたすものは (a/4, 0) と ((3a² - b²)/(4a), 0)。 -/
theorem part2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (Q : Plane) (hQ : IsCircumcenter a b Q) :
    {R | Cond2 a b Q R} = {!₂[a / 4, 0], !₂[(3 * a ^ 2 - b ^ 2) / (4 * a), 0]} := by
  sorry

/-- (3) (2) の条件をみたす点 R で △PQR∽△ABO，△QPR∽△ABO の少なくとも一方が成り立つものは
R(a/4, 0) のみ。 -/
theorem part3 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (Q : Plane) (hQ : IsCircumcenter a b Q) :
    {R | Cond2 a b Q R ∧ Cond3 a b Q R} = {!₂[a / 4, 0]} := by
  sorry

end NyushiMath.ScienceTokyo.Y2026.SciEng.Problem03
