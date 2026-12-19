module

public import Mathlib

/-!
# 横浜国立大学 2026年度入試 理系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Science/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Science.Problem03

open EuclideanGeometry Real

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(3, 0, 5)。 -/
def A : Space := !₂[3, 0, 5]

/-- 点 B(2, √2, 4)。 -/
noncomputable def B : Space := !₂[2, √2, 4]

/-- 点 C(3, 2√2, 1)。 -/
noncomputable def C : Space := !₂[3, 2 * √2, 1]

/-- 点 P(3, 0, 3)。 -/
def P : Space := !₂[3, 0, 3]

/-- 3 点 A，B，C を通る平面 α。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 球面 S の条件：中心が P であり，α に点 D で接する（α と S の共有点は D だけ）。 -/
def IsS (S : Sphere Space) (D : Space) : Prop :=
  S.center = P ∧ (α : Set Space) ∩ S = {D}

/-- 点 Q(0, 0, 5)。 -/
def Q : Space := !₂[0, 0, 5]

/-- 平面 z = 0 上の点 R(X, Y, 0)。 -/
def R (X Y : ℝ) : Space := !₂[X, Y, 0]

/-- 条件を満たす球面 S と接点 D が存在する（中心 P，半径 1 の球面と D(7/2, √2/2, 7/2)）。 -/
theorem exists_isS : ∃ S D, IsS S D := by
  sorry

/-- Q と R は異なる点である（z 座標が 5 と 0）ので，直線 QR が定まる。 -/
theorem Q_ne_R (X Y : ℝ) : Q ≠ R X Y := by
  intro h
  have := congrArg (· 2) h
  simp [Q, R] at this

/-- (1) 内積 AB→ · AC→ は 8。 -/
theorem part1 : inner ℝ (B - A) (C - A) = 8 := by
  sorry

/-- (2) 接点は D(7/2, √2/2, 7/2)，S の半径は r = 1。 -/
theorem part2 (S : Sphere Space) (D : Space) (hS : IsS S D) :
    D = !₂[7 / 2, √2 / 2, 7 / 2] ∧ S.radius = 1 := by
  sorry

/-- (3) 直線 QR が S（(2) の答えを代入：中心 P，半径 1 の球面）と共有点をもつのは，
(X - 10)² + 4Y² ≤ 100/3 のとき。 -/
theorem part3 (X Y : ℝ) :
    ((line[ℝ, Q, R X Y] : Set Space) ∩ Metric.sphere P 1).Nonempty ↔
      (X - 10) ^ 2 + 4 * Y ^ 2 ≤ 100 / 3 := by
  sorry

end NyushiMath.YNU.Y2026.Science.Problem03
