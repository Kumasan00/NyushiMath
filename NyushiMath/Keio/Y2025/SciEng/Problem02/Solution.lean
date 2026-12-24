module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 理工学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem02

open RealInnerProductSpace

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 P(1, 1)。 -/
noncomputable def P : Plane := !₂[1, 1]

/-- 点 Q(1, -1)。 -/
noncomputable def Q : Plane := !₂[1, -1]

/-- 曲線 C を表す関数 f(x) = 1/(x - 4)（x > 4 で考える）。 -/
noncomputable def f (x : ℝ) : ℝ := 1 / (x - 4)

/-- 曲線 C: y = 1/(x - 4)（x > 4）。 -/
def C : Set Plane := {X | 4 < X 0 ∧ X 1 = f (X 0)}

/-- 直線 l は点 A を接点とする曲線 C の接線：A は C 上の点で，l は A を通り，傾きが微分係数 f'(x)
（x は A の x 座標）の直線。 -/
def IsTangentAt (l : Set Plane) (A : Plane) : Prop :=
  A ∈ C ∧ l = {X | X 1 = deriv f (A 0) * (X 0 - A 0) + A 1}

/-- (2) の条件：点 B は曲線 C 上にあり，PB→・PA→ + PA→・AQ→ + AB→・AQ→ = -2/3 を満たす。 -/
def IsB (A B : Plane) : Prop :=
  B ∈ C ∧ ⟪B - P, A - P⟫ + ⟪A - P, Q - A⟫ + ⟪B - A, Q - A⟫ = -2 / 3

/-- (3) の点 A(7, 1/3)（(2) の答えを代入）。 -/
noncomputable def ansA : Plane := !₂[7, 1 / 3]

/-- (3) の点 B(19/4, 4/3)（(2) の答えを代入）。 -/
noncomputable def ansB : Plane := !₂[19 / 4, 4 / 3]

/-- 点 R(t + 4, 1/t)。 -/
noncomputable def R (t : ℝ) : Plane := !₂[t + 4, 1 / t]

/-- 点 S は線分 AR を 2 : 1 に内分する点。 -/
noncomputable def S (t : ℝ) : Plane := AffineMap.lineMap ansA (R t) (2 / 3 : ℝ)

/-- 点 T(u, v) は線分 BS を 3 : 2 に内分する点（u は `T t 0`，v は `T t 1`）。 -/
noncomputable def T (t : ℝ) : Plane := AffineMap.lineMap ansB (S t) (3 / 5 : ℝ)

/-- (3) の t の範囲：t は正の数で，点 R は点 A と異なる。 -/
def D : Set ℝ := {t | 0 < t ∧ R t ≠ ansA}

/-- (3) (サ) の対象：t が `D` を動くとき，uv の値を最小にする t 全体。 -/
def minimizers : Set ℝ := {t | t ∈ D ∧ IsMinOn (fun s ↦ T s 0 * T s 1) D t}

/-- (1) 曲線 C の接線で点 Q を通るものは存在しない。 -/
theorem part1 : ¬∃ l A, IsTangentAt l A ∧ Q ∈ l := by
  sorry

/-- (2) 曲線 C の接線で点 P を通るもの l と接点 A はただ1組で，(キ) l の方程式は y = -x/9 + 10/9，
(ク) A の座標は (7, 1/3)。(ケ) この A に対して，条件を満たす C 上の点 B はただ1つで，その座標は
(19/4, 4/3)。 -/
theorem part2 :
    (∀ l A, IsTangentAt l A ∧ P ∈ l ↔
      l = {X | X 1 = -(1 / 9) * X 0 + 10 / 9} ∧ A = !₂[7, 1 / 3]) ∧
    ∀ l A, IsTangentAt l A → P ∈ l → ∀ B, IsB A B ↔ B = !₂[19 / 4, 4 / 3] := by
  sorry

/-- (3) (コ) u = (2/5)t + 49/10，(サ) uv の値が最小となるのは t = 7√6/6 のとき（かつそのときだけ）。 -/
theorem part3 :
    (∀ t ∈ D, T t 0 = 2 / 5 * t + 49 / 10) ∧ minimizers = {7 * √6 / 6} := by
  sorry

end NyushiMath.Keio.Y2025.SciEng.Problem02
