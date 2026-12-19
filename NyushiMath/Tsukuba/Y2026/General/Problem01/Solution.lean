module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle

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
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
      (mem_affineSpan ℝ (by simp : X ∈ ({X, Y, Z} : Set Space))),
    direction_affineSpan,
    vectorSpan_eq_span_vsub_set_right ℝ (by simp : X ∈ ({X, Y, Z} : Set Space)),
    Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, vsub_self,
    Submodule.span_insert_zero, Submodule.mem_span_pair]
  simp only [vsub_eq_sub]
  constructor
  · rintro ⟨t, u, h⟩
    exact ⟨t, u, h.symm⟩
  · rintro ⟨t, u, h⟩
    exact ⟨t, u, h.symm⟩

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

/-- 三角形 PQS の面積は r = 7/9 のとき最小値 √6/27 をとる。 -/
theorem isLeast_values : IsLeast values (√6 / 27) := by
  have h79 : (7 / 9 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · refine ⟨7 / 9, h79, _, isS_of_eq h79, ?_⟩
    rw [area_eq, ← sqrt_eight_thirds_div]
    norm_num
  · -- 27(r - 7/9)² + 8/3 ≥ 8/3。
    rintro a ⟨r, hr, S, hS, rfl⟩
    rw [(part2 r hr S).1 hS, area_eq, ← sqrt_eight_thirds_div]
    gcongr
    nlinarith [sq_nonneg (r - 7 / 9)]

/-- (3) 三角形 PQS の面積の最小値は √6/27 で，そのときの r の値は 7/9。 -/
theorem part3 : IsLeast values (√6 / 27) ∧ ∀ r, IsMinimizer r ↔ r = 7 / 9 := by
  refine ⟨isLeast_values, fun r ↦ ⟨?_, ?_⟩⟩
  · -- 面積が最小値 √6/27 をとるとき，27(r - 7/9)² + 8/3 = 8/3 より r = 7/9。
    rintro ⟨hr, S, hS, hl⟩
    have h := hl.unique isLeast_values
    rw [(part2 r hr S).1 hS, area_eq, ← sqrt_eight_thirds_div,
      div_left_inj₀ (by norm_num), Real.sqrt_inj (by positivity) (by norm_num)] at h
    have h0 : (r - 7 / 9) ^ 2 = 0 := by linarith
    linear_combination (exp := 2) h0
  · rintro rfl
    have h79 : (7 / 9 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨h79, _, isS_of_eq h79, ?_⟩
    rw [area_eq]
    convert isLeast_values using 1
    rw [← sqrt_eight_thirds_div]
    norm_num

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

/-- 三角形の面積の外積による公式：3 点 X，Y，Z を頂点とする三角形の面積は ½|XY→ × XZ→|。
ラグランジュの恒等式 |a→ × b→|² = |a→|²|b→|² - (a→·b→)² (`cross_dot_cross`) により，
ベクトルの面積公式 ½√(|a→|²|b→|² - (a→·b→)²) に帰着する。 -/
theorem area_eq_norm_cross (X Y Z : Space) :
    (μHE[2] (convexHull ℝ {X, Y, Z})).toReal =
      ‖(WithLp.toLp 2 (crossProduct (Y - X).ofLp (Z - X).ofLp) : Space)‖ / 2 := by
  rw [NyushiMath.area_triangle_inner_hausdorff, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, norm_eq_sqrt_real_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, cross_dot_cross]
  congr 2
  rw [dotProduct_comm (Y - X).ofLp (Z - X).ofLp]
  ring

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
  rw [area, area_eq_norm_cross, cross_PQ_PS, norm_eq_sqrt_real_inner,
    NyushiMath.vec_inner_fin_three,
    show (1 - r) / 3 * ((1 - r) / 3) + (1 - r) / 3 * ((1 - r) / 3) +
        (1 - 3 * r) / 9 * ((1 - 3 * r) / 9) = (27 * (r - 7 / 9) ^ 2 + 8 / 3) / 9 ^ 2 by ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  ring

/-- 三角形 PQS の面積は r = 7/9 のとき最小値 √6/27 をとる。 -/
theorem isLeast_values : IsLeast values (√6 / 27) := by
  have h79 : (7 / 9 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · refine ⟨7 / 9, h79, _, isS_of_eq h79, ?_⟩
    rw [area_eq, ← sqrt_eight_thirds_div]
    norm_num
  · -- 27(r - 7/9)² + 8/3 ≥ 8/3。
    rintro a ⟨r, hr, S, hS, rfl⟩
    rw [(part2 r hr S).1 hS, area_eq, ← sqrt_eight_thirds_div]
    gcongr
    nlinarith [sq_nonneg (r - 7 / 9)]

/-- (3) 別解（外積）：三角形 PQS の面積の最小値は √6/27 で，そのときの r の値は 7/9。 -/
theorem part3 : IsLeast values (√6 / 27) ∧ ∀ r, IsMinimizer r ↔ r = 7 / 9 := by
  refine ⟨isLeast_values, fun r ↦ ⟨?_, ?_⟩⟩
  · -- 面積が最小値 √6/27 をとるとき，27(r - 7/9)² + 8/3 = 8/3 より r = 7/9。
    rintro ⟨hr, S, hS, hl⟩
    have h := hl.unique isLeast_values
    rw [(part2 r hr S).1 hS, area_eq, ← sqrt_eight_thirds_div,
      div_left_inj₀ (by norm_num), Real.sqrt_inj (by positivity) (by norm_num)] at h
    have h0 : (r - 7 / 9) ^ 2 = 0 := by linarith
    linear_combination (exp := 2) h0
  · rintro rfl
    have h79 : (7 / 9 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨h79, _, isS_of_eq h79, ?_⟩
    rw [area_eq]
    convert isLeast_values using 1
    rw [← sqrt_eight_thirds_div]
    norm_num

end Alt.CrossProduct

end NyushiMath.Tsukuba.Y2026.General.Problem01
