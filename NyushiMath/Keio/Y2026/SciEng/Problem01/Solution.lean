module

public import Mathlib

/-!
# 慶應義塾大学 2026年度入試 理工学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/SciEng/Problem01/README.md)

(5) では，座標平面を座標空間の平面 z = 0 とみて，回転体を座標空間の点集合で表す。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.SciEng.Problem01

open MeasureTheory Real Set

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 円 C：原点 O を中心とする半径 1 の円。 -/
noncomputable def C : Set Plane := Metric.sphere O 1

/-- 直線 l：点 A(3, 0) を通り傾きが t の直線。 -/
def l (t : ℝ) : Set Plane := {p | p 1 - 0 = t * (p 0 - 3)}

/-! ### (1) -/

/-- (1) (ア) 1/3：円 C と直線 l がただ1つの共有点をもつとき，その点の x 座標は 1/3 である
（そのような t と共有点 P の全体を考えると，P の x 座標の値は 1/3 だけ）。 -/
theorem part1 : {x | ∃ t P, C ∩ l t = {P} ∧ P 0 = x} = {1 / 3} := by
  sorry

/-! ### (2) -/

/-- (2) (イ) -√2/4，(ウ) √2/4：円 C と直線 l が異なる2点で交わるような t の値の範囲は
-√2/4 < t < √2/4 である。 -/
theorem part2 (t : ℝ) : (C ∩ l t).encard = 2 ↔ -(√2 / 4) < t ∧ t < √2 / 4 := by
  sorry

/-! ### (3) -/

/-- t の動く範囲 (イ) < t < (ウ)（(2) の (イ)(ウ) の値を代入）。 -/
noncomputable def range : Set ℝ := Ioo (-(√2 / 4)) (√2 / 4)

/-- P，Q は円 C と直線 l の2つの交点。 -/
def IsIntersections (t : ℝ) (P Q : Plane) : Prop := P ≠ Q ∧ C ∩ l t = {P, Q}

/-- (イ) < t < (ウ) のとき，円 C と直線 l の2つの交点 P，Q が存在する。 -/
theorem exists_isIntersections {t : ℝ} (ht : t ∈ range) : ∃ P Q, IsIntersections t P Q := by
  sorry

/-- (3) (エ) 3|t|/√(t² + 1)：2つの交点 P，Q を結ぶ線分の中点を M とすると，線分 OM の長さは
3|t|/√(t² + 1) である。 -/
theorem part3 {t : ℝ} (ht : t ∈ range) {P Q M : Plane} (hPQ : IsIntersections t P Q)
    (hM : M = midpoint ℝ P Q) : dist O M = 3 * |t| / √(t ^ 2 + 1) := by
  sorry

/-! ### (4) -/

/-- (4) の対象：t が (イ) < t < (ウ) を満たすように動くときの，2つの交点 P，Q を結ぶ線分の中点 M の
軌跡。 -/
def locus : Set Plane := {M | ∃ t ∈ range, ∃ P Q, IsIntersections t P Q ∧ M = midpoint ℝ P Q}

/-- (4) (オ) x² + y² - 3x：点 M の軌跡は，方程式 x² + y² - 3x = 0 の表す図形の 0 ≤ x < 1/3 の
部分である。 -/
theorem part4 : locus = {M | M 0 ^ 2 + M 1 ^ 2 - 3 * M 0 = 0 ∧ 0 ≤ M 0 ∧ M 0 < 1 / 3} := by
  sorry

/-! ### (5) -/

/-- 円 C と直線 l の2つの交点と原点 O を頂点とする三角形ができる t の全体：(イ) < t < (ウ) で，
3点が同一直線上にない（t = 0 のときは3点が x 軸上に並び，三角形ができない）。 -/
noncomputable def triangleRange : Set ℝ := {t ∈ range | ¬ Collinear ℝ (insert O (C ∩ l t))}

/-- 円 C と直線 l の2つの交点と原点 O を頂点とする三角形（辺と内部）。 -/
noncomputable def triangle (t : ℝ) : Set Plane := convexHull ℝ (insert O (C ∩ l t))

/-- 座標平面の点 (x, y) を座標空間の点 (x, y, 0) とみなす。 -/
noncomputable def embed (p : Plane) : Space := !₂[p 0, p 1, 0]

/-- H は点 X から直線 l へ引いた垂線と l の交点（X が l 上にあるときは X 自身）：H は l 上にあり，
XH は l に垂直。 -/
def IsFoot (t : ℝ) (X H : Plane) : Prop := H ∈ l t ∧ ∀ Y ∈ l t, inner ℝ (X - H) (Y - H) = 0

/-- 三角形を直線 l のまわりに1回転してできる立体：三角形の各点 X を，X から l へ引いた垂線と l の
交点 H を中心として，l に垂直な平面上で角 θ だけ回転した点の全体。 -/
def solid (t : ℝ) : Set Space :=
  {q | ∃ X ∈ triangle t, ∃ H, IsFoot t X H ∧ ∃ θ : ℝ,
    q = embed H + cos θ • (embed X - embed H) + (sin θ * dist X H) • !₂[0, 0, 1]}

/-- 立体の体積 V。 -/
noncomputable def V (t : ℝ) : ℝ := (volume (solid t)).toReal

/-- (5) の対象：V が最大となる t の値の全体。 -/
def maximizers : Set ℝ := {t ∈ triangleRange | IsMaxOn V triangleRange t}

/-- (5) (カ) ±√2/5：V が最大となる t の値は √2/5 と -√2/5 である。 -/
theorem part5 : maximizers = {√2 / 5, -(√2 / 5)} := by
  sorry

end NyushiMath.Keio.Y2026.SciEng.Problem01
