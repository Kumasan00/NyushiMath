module

public import Mathlib

/-!
# 筑波大学 2026年度入試 文理共通 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem01

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(1, 0, 0)。 -/
def A : Space := !₂[1, 0, 0]

/-- 点 B(0, 1, 0)。 -/
def B : Space := !₂[0, 1, 0]

/-- 点 C(0, 0, 1)。 -/
def C : Space := !₂[0, 0, 1]

/-- 点 P(1/3, 0, 0)。 -/
noncomputable def P : Space := !₂[1 / 3, 0, 0]

/-- 点 Q(0, 1/3, 0)。 -/
noncomputable def Q : Space := !₂[0, 1 / 3, 0]

/-- R は線分 AC を 1 - r : r に内分する点。 -/
noncomputable def R (r : ℝ) : Space := AffineMap.lineMap A C (1 - r)

/-- S は P，Q，R を通る平面と線分 BC の交点。 -/
def IsS (r : ℝ) (S : Space) : Prop := S ∈ affineSpan ℝ {P, Q, R r} ∧ S ∈ segment ℝ B C

/-- 三角形 PQS の面積：3頂点の凸包の面積（2次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def area (S : Space) : ℝ := (μHE[2] (convexHull ℝ {P, Q, S})).toReal

/-- (3) の対象：r が 0 < r < 1 の範囲を動くときの三角形 PQS の面積の値全体。 -/
def values : Set ℝ := {a | ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ S, IsS r S ∧ area S = a}

/-- (3) の対象：0 < r < 1 で，r のときの三角形 PQS の面積が最小となる。 -/
def IsMinimizer (r : ℝ) : Prop := r ∈ Set.Ioo 0 1 ∧ ∃ S, IsS r S ∧ IsLeast values (area S)

/-- (1) R の座標は (r, 0, 1 - r)。 -/
theorem part1 (r : ℝ) (hr : r ∈ Set.Ioo 0 1) : R r = !₂[r, 0, 1 - r] := by
  sorry

/-- 0 < r < 1 のとき，P，Q，R は一直線上になく，P，Q，R を通る平面がただ1つ定まる。 -/
theorem not_collinear_PQR {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : ¬ Collinear ℝ {P, Q, R r} := by
  sorry

/-- 0 < r < 1 のとき，P，Q，R を通る平面と線分 BC の交点 S はただ1つ存在する。 -/
theorem existsUnique_isS {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : ∃! S, IsS r S := by
  sorry

/-- (2) S の座標は (0, r, 1 - r)。 -/
theorem part2 (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (S : Space) : IsS r S ↔ S = !₂[0, r, 1 - r] := by
  sorry

/-- 0 < r < 1 のとき，P，Q，S は一直線上になく，三角形 PQS ができる。 -/
theorem not_collinear_PQS {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {S : Space} (hS : IsS r S) :
    ¬ Collinear ℝ {P, Q, S} := by
  sorry

/-- (3) 三角形 PQS の面積の最小値は √6/27 で，そのときの r の値は 7/9。 -/
theorem part3 : IsLeast values (√6 / 27) ∧ ∀ r, IsMinimizer r ↔ r = 7 / 9 := by
  sorry

end NyushiMath.Tsukuba.Y2026.General.Problem01
