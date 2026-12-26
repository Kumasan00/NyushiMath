module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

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

open RealInnerProductSpace

/-- 共面条件：点 W が 3 点 X，Y，Z を通る平面上にあるのは，実数 t，u を用いて
XW→ = t XY→ + u XZ→ と表せるとき。 -/
theorem mem_plane_iff {X Y Z W : Space} :
    W ∈ affineSpan ℝ {X, Y, Z} ↔ ∃ t u : ℝ, W - X = t • (Y - X) + u • (Z - X) := by
  rw [NyushiMath.mem_affineSpan_iff_exists_vsub_eq]
  simp only [vsub_eq_sub]

/-- 直線 PQ 上の点の z 座標は 0。 -/
theorem coord_two_eq_zero_of_mem_line_PQ {X : Space} (hX : X ∈ line[ℝ, P, Q]) : X 2 = 0 := by
  obtain ⟨h, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hX
  simp [AffineMap.lineMap_apply_module, P, Q]

/-- P ≠ Q。 -/
theorem P_ne_Q : P ≠ Q := by
  rw [P, Q, Ne, NyushiMath.vec_eq_iff_fin_three]
  norm_num

/-- (1) R の座標は (r, 0, 1 - r)。 -/
theorem part1 (r : ℝ) (_hr : r ∈ Set.Ioo 0 1) : R r = !₂[r, 0, 1 - r] := by
  -- OR→ = r OA→ + (1 - r) OC→ = r(1, 0, 0) + (1 - r)(0, 0, 1)。
  rw [R, AffineMap.lineMap_apply_module, A, C, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- 0 < r < 1 のとき，P，Q，R は一直線上になく，P，Q，R を通る平面がただ1つ定まる。 -/
theorem not_collinear_PQR {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : ¬ Collinear ℝ {P, Q, R r} := by
  -- 一直線上にあるとすると R は直線 PQ 上にあり，z 座標 1 - r が 0 となって r < 1 に反する。
  intro hcol
  have hR : R r ∈ line[ℝ, P, Q] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) P_ne_Q
  replace hR := coord_two_eq_zero_of_mem_line_PQ hR
  rw [part1 r hr] at hR
  simp at hR
  linarith [hr.2]

/-- S が線分 BC 上にあれば，実数 s（0 ≤ s ≤ 1）を用いて OS→ = (1 - s)OB→ + s OC→ = (0, 1 - s, s)
と表せる。 -/
theorem exists_of_mem_segment_BC {S : Space} (hS : S ∈ segment ℝ B C) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, S = !₂[0, 1 - s, s] := by
  obtain ⟨a, s, ha, hs, has, rfl⟩ := hS
  refine ⟨s, ⟨hs, by linarith⟩, ?_⟩
  rw [B, C, NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- S(0, 1 - s, s) が平面 PQR 上にあるとき，PS→ = t PQ→ + u PR→ の成分を比較すると
s = 1 - r。 -/
theorem eq_of_mem_plane {r s : ℝ} (hr : r ∈ Set.Ioo 0 1)
    (hS : (!₂[0, 1 - s, s] : Space) ∈ affineSpan ℝ {P, Q, R r}) : s = 1 - r := by
  obtain ⟨t, u, h⟩ := mem_plane_iff.1 hS
  rw [part1 r hr, P, Q, NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three,
    NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three,
    NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three] at h
  obtain ⟨hx, hy, hz⟩ := h
  -- y 成分から t = 3(1 - s)，これと x 成分から 2/3 - s = (r - 1/3)u，z 成分 s = (1 - r)u と
  -- 辺々加えて 2/3 = (2/3)u，よって u = 1，s = 1 - r。
  have hu : u = 1 := by linear_combination (-3 / 2 : ℝ) * (hx + hy + hz)
  subst hu
  linear_combination hz

/-- S が P，Q，R を通る平面と線分 BC の交点ならば，S = (0, r, 1 - r)。 -/
theorem eq_of_isS {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {S : Space} (hS : IsS r S) :
    S = !₂[0, r, 1 - r] := by
  obtain ⟨s, -, rfl⟩ := exists_of_mem_segment_BC hS.2
  have hs := eq_of_mem_plane hr hS.1
  subst hs
  rw [NyushiMath.vec_eq_iff_fin_three]
  refine ⟨rfl, by ring, rfl⟩

/-- 点 (0, r, 1 - r) は P，Q，R を通る平面と線分 BC の交点：PS→ = 3r PQ→ + PR→，
OS→ = r OB→ + (1 - r) OC→。 -/
theorem isS_of_eq {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : IsS r !₂[0, r, 1 - r] := by
  refine ⟨mem_plane_iff.2 ⟨3 * r, 1, ?_⟩, r, 1 - r, hr.1.le, by linarith [hr.2], by ring, ?_⟩
  · rw [part1 r hr, P, Q, NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three,
      NyushiMath.vec_sub_fin_three, NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rw [B, C, NyushiMath.vec_smul_fin_three, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- 0 < r < 1 のとき，P，Q，R を通る平面と線分 BC の交点 S はただ1つ存在する。 -/
theorem existsUnique_isS {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : ∃! S, IsS r S := by
  exact ⟨_, isS_of_eq hr, fun _ hS ↦ eq_of_isS hr hS⟩

/-- (2) S の座標は (0, r, 1 - r)。 -/
theorem part2 (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (S : Space) : IsS r S ↔ S = !₂[0, r, 1 - r] := by
  exact ⟨eq_of_isS hr, fun h ↦ h ▸ isS_of_eq hr⟩

/-- 0 < r < 1 のとき，P，Q，S は一直線上になく，三角形 PQS ができる。 -/
theorem not_collinear_PQS {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {S : Space} (hS : IsS r S) :
    ¬ Collinear ℝ {P, Q, S} := by
  -- 一直線上にあるとすると S は直線 PQ 上にあり，z 座標 1 - r が 0 となって r < 1 に反する。
  intro hcol
  have hS' : S ∈ line[ℝ, P, Q] :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) P_ne_Q
  replace hS' := coord_two_eq_zero_of_mem_line_PQ hS'
  rw [(part2 r hr S).1 hS] at hS'
  simp at hS'
  linarith [hr.2]

/-- PQ→ = (-1/3, 1/3, 0) より |PQ→|² = 2/9。 -/
theorem norm_sq_PQ : ‖Q - P‖ ^ 2 = 2 / 9 := by
  rw [← real_inner_self_eq_norm_sq, P, Q, NyushiMath.vec_sub_fin_three,
    NyushiMath.vec_inner_fin_three]
  norm_num

/-- PS→ = (-1/3, r, 1 - r) より |PS→|² = 2r² - 2r + 10/9。 -/
theorem norm_sq_PS (r : ℝ) : ‖!₂[0, r, 1 - r] - P‖ ^ 2 = 2 * r ^ 2 - 2 * r + 10 / 9 := by
  rw [← real_inner_self_eq_norm_sq, P, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
  ring

/-- PQ→·PS→ = (3r + 1)/9。 -/
theorem inner_PQ_PS (r : ℝ) : ⟪Q - P, !₂[0, r, 1 - r] - P⟫ = (3 * r + 1) / 9 := by
  rw [P, Q, NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three,
    NyushiMath.vec_inner_fin_three]
  ring

/-- 三角形の面積のベクトルの公式 ½√(|PQ→|²|PS→|² - (PQ→·PS→)²) より，三角形 PQS の面積は
(1/18)√(27r² - 42r + 19) = (1/18)√(27(r - 7/9)² + 8/3)。 -/
theorem area_eq (r : ℝ) : area !₂[0, r, 1 - r] = √(27 * (r - 7 / 9) ^ 2 + 8 / 3) / 18 := by
  rw [area, NyushiMath.area_triangle_inner_hausdorff, norm_sq_PQ, norm_sq_PS, inner_PQ_PS,
    show 2 / 9 * (2 * r ^ 2 - 2 * r + 10 / 9) - ((3 * r + 1) / 9) ^ 2 =
      (27 * (r - 7 / 9) ^ 2 + 8 / 3) / 9 ^ 2 by ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- √(8/3)/18 = √6/27。 -/
theorem sqrt_eight_thirds_div : √(8 / 3) / 18 = √6 / 27 := by
  rw [show (8 / 3 : ℝ) = (2 / 3) ^ 2 * 6 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]
  ring

/-- 三角形 PQS の面積が √(27(r - 7/9)² + 8/3)/18 で表されるとき，面積は r = 7/9 のとき最小値
√6/27 をとる。 -/
theorem isLeast_values_of_area_eq
    (harea : ∀ r, area !₂[0, r, 1 - r] = √(27 * (r - 7 / 9) ^ 2 + 8 / 3) / 18) :
    IsLeast values (√6 / 27) := by
  have h79 : (7 / 9 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · refine ⟨7 / 9, h79, _, isS_of_eq h79, ?_⟩
    rw [harea, ← sqrt_eight_thirds_div]
    norm_num
  · -- 27(r - 7/9)² + 8/3 ≥ 8/3。
    rintro a ⟨r, hr, S, hS, rfl⟩
    rw [(part2 r hr S).1 hS, harea, ← sqrt_eight_thirds_div]
    gcongr
    nlinarith [sq_nonneg (r - 7 / 9)]

/-- 三角形 PQS の面積が √(27(r - 7/9)² + 8/3)/18 で表されるとき，面積が最小となる r は 7/9 だけ。 -/
theorem isMinimizer_iff_of_area_eq
    (harea : ∀ r, area !₂[0, r, 1 - r] = √(27 * (r - 7 / 9) ^ 2 + 8 / 3) / 18) (r : ℝ) :
    IsMinimizer r ↔ r = 7 / 9 := by
  constructor
  · -- 面積が最小値 √6/27 をとるとき，27(r - 7/9)² + 8/3 = 8/3 より r = 7/9。
    rintro ⟨hr, S, hS, hl⟩
    have h := hl.unique (isLeast_values_of_area_eq harea)
    rw [(part2 r hr S).1 hS, harea, ← sqrt_eight_thirds_div,
      div_left_inj₀ (by norm_num), Real.sqrt_inj (by positivity) (by norm_num)] at h
    have h0 : (r - 7 / 9) ^ 2 = 0 := by linarith
    linear_combination (exp := 2) h0
  · rintro rfl
    have h79 : (7 / 9 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨h79, _, isS_of_eq h79, ?_⟩
    rw [harea]
    convert isLeast_values_of_area_eq harea using 1
    rw [← sqrt_eight_thirds_div]
    norm_num

/-- (3) 三角形 PQS の面積の最小値は √6/27 で，そのときの r の値は 7/9。 -/
theorem part3 : IsLeast values (√6 / 27) ∧ ∀ r, IsMinimizer r ↔ r = 7 / 9 :=
  ⟨isLeast_values_of_area_eq area_eq, isMinimizer_iff_of_area_eq area_eq⟩

namespace Alt.NormalVector

/-- n→ = (3(1 - r), 3(1 - r), 1 - 3r) は PQ→ = (-1/3, 1/3, 0) に垂直。 -/
theorem inner_normal_PQ (r : ℝ) :
    ⟪(!₂[3 * (1 - r), 3 * (1 - r), 1 - 3 * r] : Space), Q - P⟫ = 0 := by
  rw [P, Q, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
  ring

/-- n→ = (3(1 - r), 3(1 - r), 1 - 3r) は PR→ = (r - 1/3, 0, 1 - r) に垂直。 -/
theorem inner_normal_PR {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ⟪(!₂[3 * (1 - r), 3 * (1 - r), 1 - 3 * r] : Space), R r - P⟫ = 0 := by
  rw [part1 r hr, P, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three]
  ring

/-- 平面 PQR 上の点 X について，PX→ = t PQ→ + u PR→ より n→·PX→ = 0
（n→ = (3(1 - r), 3(1 - r), 1 - 3r) は平面 PQR の法線ベクトル）。 -/
theorem inner_normal_of_mem_plane {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {X : Space}
    (hX : X ∈ affineSpan ℝ {P, Q, R r}) :
    ⟪(!₂[3 * (1 - r), 3 * (1 - r), 1 - 3 * r] : Space), X - P⟫ = 0 := by
  obtain ⟨t, u, h⟩ := mem_plane_iff.1 hX
  rw [h, inner_add_right, inner_smul_right, inner_smul_right, inner_normal_PQ,
    inner_normal_PR hr]
  ring

/-- (2) 別解（法線ベクトル）：S の座標は (0, r, 1 - r)。 -/
theorem part2 (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (S : Space) : IsS r S ↔ S = !₂[0, r, 1 - r] := by
  refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ isS_of_eq hr⟩
  -- S(0, 1 - s, s) とおくと，n→·PS→ = 2(1 - r) - 2s = 0 より s = 1 - r。
  obtain ⟨s, -, rfl⟩ := exists_of_mem_segment_BC hS.2
  have h := inner_normal_of_mem_plane hr hS.1
  rw [P, NyushiMath.vec_sub_fin_three, NyushiMath.vec_inner_fin_three] at h
  rw [NyushiMath.vec_eq_iff_fin_three]
  exact ⟨rfl, by linear_combination (1 / 2 : ℝ) * h, by linear_combination (-1 / 2 : ℝ) * h⟩

end Alt.NormalVector

namespace Alt.CrossProduct

/-- PQ→ × PS→ = (-1/3, 1/3, 0) × (-1/3, r, 1 - r) = ((1 - r)/3, (1 - r)/3, (1 - 3r)/9)。 -/
theorem cross_PQ_PS (r : ℝ) :
    crossProduct (Q - P).ofLp (!₂[0, r, 1 - r] - P).ofLp =
      ![(1 - r) / 3, (1 - r) / 3, (1 - 3 * r) / 9] := by
  rw [P, Q, NyushiMath.vec_sub_fin_three, NyushiMath.vec_sub_fin_three, cross_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- 三角形 PQS の面積は ½|PQ→ × PS→| = (1/18)√(27r² - 42r + 19)
= (1/18)√(27(r - 7/9)² + 8/3)。 -/
theorem area_eq (r : ℝ) : area !₂[0, r, 1 - r] = √(27 * (r - 7 / 9) ^ 2 + 8 / 3) / 18 := by
  rw [area, NyushiMath.area_triangle_cross_hausdorff, cross_PQ_PS, norm_eq_sqrt_real_inner,
    NyushiMath.vec_inner_fin_three,
    show (1 - r) / 3 * ((1 - r) / 3) + (1 - r) / 3 * ((1 - r) / 3) +
        (1 - 3 * r) / 9 * ((1 - 3 * r) / 9) = (27 * (r - 7 / 9) ^ 2 + 8 / 3) / 9 ^ 2 by ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- (3) 別解（外積）：三角形 PQS の面積の最小値は √6/27 で，そのときの r の値は 7/9。 -/
theorem part3 : IsLeast values (√6 / 27) ∧ ∀ r, IsMinimizer r ↔ r = 7 / 9 :=
  ⟨isLeast_values_of_area_eq area_eq, isMinimizer_iff_of_area_eq area_eq⟩

end Alt.CrossProduct

namespace Alt.SkewLines

/-- 直線 PQ は平面 x + y + z = 1/3 に含まれる。 -/
theorem line_PQ_subset {X : Space} (hX : X ∈ line[ℝ, P, Q]) : X 0 + X 1 + X 2 = 1 / 3 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hX
  simp [AffineMap.lineMap_apply_module, P, Q]
  ring

/-- S(0, r, 1 - r) は平面 x + y + z = 1 上にあるので，直線 PQ 上の点 X について，XS→ の成分の和は
2/3 で，|XS→|² = 4/27 + (XS→ - (2/9)(1, 1, 1) の大きさの 2 乗)（2 平面 x + y + z = 1/3，
x + y + z = 1 の距離は 2√3/9 で，(1, 1, 1) は平面に垂直）。 -/
theorem dist_sq_eq {X : Space} (hX : X ∈ line[ℝ, P, Q]) (r : ℝ) :
    dist !₂[0, r, 1 - r] X ^ 2 =
      4 / 27 + ((-X 0 - 2 / 9) ^ 2 + (r - X 1 - 2 / 9) ^ 2 + (1 - r - X 2 - 2 / 9) ^ 2) := by
  rw [NyushiMath.dist_sq_eq_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-4 / 9 : ℝ) * line_PQ_subset hX

/-- (2√3/9)² = 4/27。 -/
theorem two_mul_sqrt_three_div_sq : (2 * √3 / 9) ^ 2 = 4 / 27 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- S と直線 PQ の距離 h は，平行な 2 平面 x + y + z = 1/3，x + y + z = 1 の距離 2√3/9 以上。 -/
theorem le_infDist (r : ℝ) :
    2 * √3 / 9 ≤ Metric.infDist !₂[0, r, 1 - r] (line[ℝ, P, Q] : Set Space) := by
  refine (Metric.le_infDist ⟨P, left_mem_affineSpan_pair ℝ P Q⟩).2 fun X hX ↦ ?_
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [two_mul_sqrt_three_div_sq, dist_sq_eq hX]
  exact le_add_of_nonneg_right (by positivity)

/-- h = 2√3/9 となるのは r = 7/9 のときだけ：S から直線 PQ に下ろした垂線の足 K について
KS→ = (2/9)(1, 1, 1)，つまり K(-2/9, r - 2/9, 7/9 - r) となるときで，K が直線 PQ 上にあるのは
r = 7/9 のとき。 -/
theorem infDist_eq_iff (r : ℝ) :
    Metric.infDist !₂[0, r, 1 - r] (line[ℝ, P, Q] : Set Space) = 2 * √3 / 9 ↔ r = 7 / 9 := by
  constructor
  · intro h
    obtain ⟨K, hK, hKd⟩ := (AffineSubspace.isClosed_of_finiteDimensional
      line[ℝ, P, Q]).exists_infDist_eq_dist ⟨P, left_mem_affineSpan_pair ℝ P Q⟩ !₂[0, r, 1 - r]
    have hd := dist_sq_eq hK r
    rw [← hKd, h, two_mul_sqrt_three_div_sq] at hd
    -- z 座標を比べて 1 - r - 0 = 2/9
    have hz : (1 - r - K 2 - 2 / 9) ^ 2 = 0 := by
      linarith [sq_nonneg (-K 0 - 2 / 9), sq_nonneg (r - K 1 - 2 / 9),
        sq_nonneg (1 - r - K 2 - 2 / 9)]
    rw [coord_two_eq_zero_of_mem_line_PQ hK] at hz
    linarith [pow_eq_zero_iff two_ne_zero |>.1 hz]
  · rintro rfl
    refine le_antisymm ?_ (le_infDist _)
    -- K(-2/9, 5/9, 0) は OK→ = OP→ + (5/3)PQ→ より直線 PQ 上にある
    have hK : (!₂[-2 / 9, 5 / 9, 0] : Space) ∈ line[ℝ, P, Q] := by
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨5 / 3, ?_⟩
      rw [AffineMap.lineMap_apply_module, P, Q, NyushiMath.vec_smul_fin_three,
        NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
        NyushiMath.vec_eq_iff_fin_three]
      norm_num
    refine (Metric.infDist_le_dist_of_mem hK).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [dist_sq_eq hK, two_mul_sqrt_three_div_sq]
    simp
    norm_num

/-- 底辺 PQ = √2/3 は一定で，三角形 PQS の面積は (√2/6)h（h は S と直線 PQ の距離）。 -/
theorem area_eq (r : ℝ) : area !₂[0, r, 1 - r] =
    √2 / 3 * Metric.infDist !₂[0, r, 1 - r] (line[ℝ, P, Q] : Set Space) / 2 := by
  have hPQ : dist P Q = √2 / 3 := by
    rw [dist_comm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_PQ,
      show (2 / 9 : ℝ) = 2 / 3 ^ 2 by norm_num, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [area, show ({P, Q, !₂[0, r, 1 - r]} : Set Space) = {!₂[0, r, 1 - r], P, Q} by
    rw [Set.pair_comm Q, Set.insert_comm P],
    NyushiMath.area_triangle_infDist_hausdorff, hPQ]

/-- h = 2√3/9 のときの面積は (1/2)・(√2/3)・(2√3/9) = √6/27。 -/
theorem area_min : √2 / 3 * (2 * √3 / 9) / 2 = √6 / 27 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  ring

/-- 面積の最小値は √6/27（r = 7/9 で h が最小値 2√3/9 をとる）。 -/
theorem isLeast_values : IsLeast values (√6 / 27) := by
  have h79 : (7 / 9 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · refine ⟨7 / 9, h79, _, isS_of_eq h79, ?_⟩
    rw [area_eq, (infDist_eq_iff _).2 rfl, area_min]
  · rintro a ⟨r, hr, S, hS, rfl⟩
    rw [(part2 r hr S).1 hS, area_eq, ← area_min]
    gcongr
    exact le_infDist r

/-- (3) 別解（ねじれの位置の 2 直線の距離）：三角形 PQS の面積の最小値は √6/27 で，そのときの r の
値は 7/9。 -/
theorem part3 : IsLeast values (√6 / 27) ∧ ∀ r, IsMinimizer r ↔ r = 7 / 9 := by
  refine ⟨isLeast_values, fun r ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hr, S, hS, hl⟩
    have h := hl.unique isLeast_values
    rw [(part2 r hr S).1 hS, area_eq, ← area_min] at h
    have h2 : 0 < √2 / 3 := by positivity
    exact (infDist_eq_iff r).1 (mul_left_cancel₀ h2.ne' (by linarith))
  · rintro rfl
    have h79 : (7 / 9 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨h79, _, isS_of_eq h79, ?_⟩
    rw [area_eq, (infDist_eq_iff _).2 rfl, area_min]
    exact isLeast_values

end Alt.SkewLines

end NyushiMath.Tsukuba.Y2026.General.Problem01
