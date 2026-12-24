module

public import Mathlib
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 早稲田大学 2026年度入試 基幹・創造・先進理工学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SciEng/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SciEng.Problem03

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 点 A(0, 0, 1)。 -/
def A : Space := !₂[0, 0, 1]

/-- 点 B(1, 1, 0)。 -/
def B : Space := !₂[1, 1, 0]

/-- 点 P(a, 0, 0)。 -/
def P (a : ℝ) : Space := !₂[a, 0, 0]

/-- 直線 ℓ：2 点 (0, 2, 0)，(0, 0, 2) を通る直線。 -/
noncomputable def ℓ : AffineSubspace ℝ Space := line[ℝ, !₂[0, 2, 0], !₂[0, 0, 2]]

/-- 3 点 A，B，P が定める平面。 -/
noncomputable def plane (a : ℝ) : AffineSubspace ℝ Space := affineSpan ℝ {A, B, P a}

/-- (2)(3) の点 Q：平面 ABP と直線 ℓ の交点（(1) の答えを代入）。 -/
def Q (a : ℝ) : Space := !₂[0, a, 2 - a]

/-- 4 点 X，Y，Z，W が（この順に）四角形 XYZW を成す：どの 3 頂点も同一直線上になく（頂点は相異なり，
隣り合う 2 辺は一直線にならない），向かい合う辺（XY と ZW，YZ と WX）は共有点をもたない。 -/
def IsQuadrilateral (X Y Z W : Space) : Prop :=
  (¬ Collinear ℝ {X, Y, Z} ∧ ¬ Collinear ℝ {Y, Z, W} ∧
      ¬ Collinear ℝ {Z, W, X} ∧ ¬ Collinear ℝ {W, X, Y}) ∧
    Disjoint (segment ℝ X Y) (segment ℝ Z W) ∧ Disjoint (segment ℝ Y Z) (segment ℝ W X)

/-- (2) の対象：4 点 A，B，P，Q が四角形 APBQ を成し，線分 AB と線分 PQ が交わる。 -/
def Condition (a : ℝ) : Prop :=
  IsQuadrilateral A (P a) B (Q a) ∧ (segment ℝ A B ∩ segment ℝ (P a) (Q a)).Nonempty

/-- 四角形 APBQ（対角線 AB，PQ が交わるので，4 頂点の凸包）の面積
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）。 -/
noncomputable def area (a : ℝ) : ℝ := (μHE[2] (convexHull ℝ {A, P a, B, Q a})).toReal

/-- 直線 ℓ 上の点は (0, 2 - 2u, 2u) と表される。 -/
theorem mem_ℓ_iff {X : Space} : X ∈ ℓ ↔ ∃ u : ℝ, X = !₂[0, 2 - 2 * u, 2 * u] := by
  have h (u : ℝ) : AffineMap.lineMap (!₂[0, 2, 0] : Space) !₂[0, 0, 2] u =
      !₂[0, 2 - 2 * u, 2 * u] := by
    rw [AffineMap.lineMap_apply_module, NyushiMath.vec_smul_fin_three,
      NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
      NyushiMath.vec_eq_iff_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  simp only [ℓ, mem_affineSpan_pair_iff_exists_lineMap_eq, h, eq_comm]

/-- 平面 ABP 上の点は，AX→ = s AB→ + t AP→ より (s + ta, s, 1 - s - t) と表される。 -/
theorem mem_plane_iff {a : ℝ} {X : Space} :
    X ∈ plane a ↔ ∃ s t : ℝ, X = !₂[s + t * a, s, 1 - s - t] := by
  have h (s t : ℝ) : s • (B -ᵥ A) + t • (P a -ᵥ A) + A = !₂[s + t * a, s, 1 - s - t] := by
    simp only [A, B, P, vsub_eq_sub, NyushiMath.vec_smul_fin_three, NyushiMath.vec_sub_fin_three,
      NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  simp only [plane, NyushiMath.mem_affineSpan_iff_exists_vsub_eq, ← h, vsub_eq_sub,
    sub_eq_iff_eq_add]

/-- (1) 平面 ABP と直線 ℓ の交点 Q はただ 1 つあり，その座標は (0, a, 2 - a)。 -/
theorem part1 (a : ℝ) : (plane a : Set Space) ∩ ℓ = {!₂[0, a, 2 - a]} := by
  ext X
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff, mem_plane_iff, mem_ℓ_iff]
  constructor
  · rintro ⟨⟨s, t, rfl⟩, u, h⟩
    obtain ⟨h₁, h₂, h₃⟩ := NyushiMath.vec_eq_iff_fin_three.1 h
    -- 第2式と第3式の和から t = -1，第1式から s = a
    obtain rfl : t = -1 := by linarith
    exact NyushiMath.vec_eq_iff_fin_three.2 ⟨h₁, by linarith, by linarith⟩
  · rintro rfl
    exact ⟨⟨a, -1, NyushiMath.vec_eq_iff_fin_three.2 ⟨by ring, rfl, by ring⟩⟩,
      1 - a / 2, NyushiMath.vec_eq_iff_fin_three.2 ⟨rfl, by ring, by ring⟩⟩

/-- 線分 AB 上の点は (u, u, 1 - u)（0 ≤ u ≤ 1）と表される。 -/
theorem mem_segment_AB_iff {X : Space} :
    X ∈ segment ℝ A B ↔ ∃ u ∈ Set.Icc (0 : ℝ) 1, X = !₂[u, u, 1 - u] := by
  have h (u : ℝ) : A + u • (B - A) = !₂[u, u, 1 - u] := by
    simp only [A, B, NyushiMath.vec_smul_fin_three, NyushiMath.vec_sub_fin_three,
      NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  simp only [segment_eq_image', h, Set.mem_image, eq_comm]

/-- 線分 PQ 上の点は ((1 - v)a, va, v(2 - a))（0 ≤ v ≤ 1）と表される。 -/
theorem mem_segment_PQ_iff {a : ℝ} {X : Space} :
    X ∈ segment ℝ (P a) (Q a) ↔
      ∃ v ∈ Set.Icc (0 : ℝ) 1, X = !₂[(1 - v) * a, v * a, v * (2 - a)] := by
  have h (v : ℝ) : P a + v • (Q a - P a) = !₂[(1 - v) * a, v * a, v * (2 - a)] := by
    simp only [P, Q, NyushiMath.vec_smul_fin_three, NyushiMath.vec_sub_fin_three,
      NyushiMath.vec_add_fin_three, NyushiMath.vec_eq_iff_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  simp only [segment_eq_image', h, Set.mem_image, eq_comm]

/-- a = 0 のとき，P(0, 0, 0)，A(0, 0, 1)，Q(0, 0, 2) は z 軸上にあり，一直線上に並ぶ。 -/
theorem collinear_QAP_zero : Collinear ℝ {Q 0, A, P 0} := by
  refine (collinear_iff_of_mem (p₀ := P 0) (by simp)).2 ⟨A, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, A, P, Q,
    vadd_eq_add, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
    NyushiMath.vec_eq_iff_fin_three]
  exact ⟨⟨2, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩

/-- a = 2 のとき，P(2, 0, 0)，B(1, 1, 0)，Q(0, 2, 0) は一直線上に並ぶ。 -/
theorem collinear_PBQ_two : Collinear ℝ {P 2, B, Q 2} := by
  refine (collinear_iff_of_mem (p₀ := P 2) (by simp)).2 ⟨!₂[-1, 1, 0], ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, B, P, Q,
    vadd_eq_add, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
    NyushiMath.vec_eq_iff_fin_three]
  exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩

/-- 線分 AB と線分 PQ が交わるならば，a = 0 であるか，PQ の中点（v = 1/2）が線分 AB 上の点
（u = a/2）になって 0 ≤ a ≤ 2。 -/
theorem mem_Icc_of_inter_nonempty {a : ℝ}
    (h : (segment ℝ A B ∩ segment ℝ (P a) (Q a)).Nonempty) : 0 ≤ a ∧ a ≤ 2 := by
  obtain ⟨X, hAB, hPQ⟩ := h
  obtain ⟨u, ⟨hu₀, hu₁⟩, rfl⟩ := mem_segment_AB_iff.1 hAB
  obtain ⟨v, -, h⟩ := mem_segment_PQ_iff.1 hPQ
  obtain ⟨h₁, h₂, -⟩ := NyushiMath.vec_eq_iff_fin_three.1 h
  have hv : (1 - 2 * v) * a = 0 := by linarith
  rcases mul_eq_zero.1 hv with hv | rfl
  · obtain rfl : v = 1 / 2 := by linarith
    constructor <;> linarith
  · norm_num

/-- 0 ≤ a ≤ 2 ならば，PQ の中点 (a/2, a/2, 1 - a/2) は線分 AB 上にあり，線分 AB と線分 PQ は交わる。 -/
theorem inter_nonempty {a : ℝ} (h₀ : 0 ≤ a) (h₂ : a ≤ 2) :
    (segment ℝ A B ∩ segment ℝ (P a) (Q a)).Nonempty :=
  ⟨!₂[a / 2, a / 2, 1 - a / 2],
    mem_segment_AB_iff.2 ⟨a / 2, ⟨by linarith, by linarith⟩, rfl⟩,
    mem_segment_PQ_iff.2 ⟨1 / 2, by norm_num,
      NyushiMath.vec_eq_iff_fin_three.2 ⟨by ring, by ring, by ring⟩⟩⟩

/-- 3 点 X，Y，Z は，XY→ × XZ→ の x 成分が 0 でなければ，一直線上にない。 -/
theorem not_collinear_of_cross {X Y Z : Space}
    (h : (Y 1 - X 1) * (Z 2 - X 2) - (Y 2 - X 2) * (Z 1 - X 1) ≠ 0) :
    ¬ Collinear ℝ {X, Y, Z} := by
  rw [← affineIndependent_iff_not_collinear_set,
    NyushiMath.affineIndependent_iff_cross_ne_zero_fin_three]
  intro h0
  apply h
  simpa only [cross_apply, Matrix.cons_val_zero, PiLp.sub_apply, Pi.zero_apply] using congrFun h0 0

/-- 0 < a < 2 ならば，4 点 A，P，B，Q のどの 3 点も一直線上になく，辺 AP と BQ，辺 PB と QA は
共有点をもたないので，四角形 APBQ ができる。 -/
theorem isQuadrilateral {a : ℝ} (h₀ : 0 < a) (h₂ : a < 2) :
    IsQuadrilateral A (P a) B (Q a) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact not_collinear_of_cross (by simp [A, B, P])
  · exact not_collinear_of_cross (by simpa [B, P, Q] using by linarith)
  · exact not_collinear_of_cross (by simp [A, B, Q]; ring_nf; norm_num)
  · exact not_collinear_of_cross (by simp [A, P, Q]; ring_nf; exact h₀.ne')
  -- 辺 AP 上では y = 0，辺 BQ 上では y > 0
  · rw [Set.disjoint_left]
    rintro X ⟨p, q, hp, hq, hpq, rfl⟩ ⟨r, s, hr, hs, hrs, h⟩
    simp only [A, B, P, Q, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
      NyushiMath.vec_eq_iff_fin_three] at h
    have := h.2.1
    rcases hs.eq_or_lt with rfl | hs
    · linarith
    · linarith [mul_pos hs h₀]
  -- 辺 PB 上では z = 0，辺 QA 上では z > 0
  · rw [Set.disjoint_left]
    rintro X ⟨p, q, hp, hq, hpq, rfl⟩ ⟨r, s, hr, hs, hrs, h⟩
    simp only [A, B, P, Q, NyushiMath.vec_smul_fin_three, NyushiMath.vec_add_fin_three,
      NyushiMath.vec_eq_iff_fin_three] at h
    have := h.2.2
    rcases hr.eq_or_lt with rfl | hr
    · linarith
    · linarith [mul_pos hr (sub_pos.2 h₂)]

/-- (2) 4 点 A，B，P，Q が四角形 APBQ を成し，線分 AB と線分 PQ が交わるための条件は 0 < a < 2。 -/
theorem part2 (a : ℝ) : Condition a ↔ 0 < a ∧ a < 2 := by
  constructor
  · rintro ⟨⟨⟨-, hPBQ, -, hQAP⟩, -⟩, h⟩
    obtain ⟨h₀, h₂⟩ := mem_Icc_of_inter_nonempty h
    refine ⟨h₀.lt_of_ne ?_, h₂.lt_of_ne ?_⟩
    · rintro rfl
      exact hQAP collinear_QAP_zero
    · rintro rfl
      exact hPBQ collinear_PBQ_two
  · rintro ⟨h₀, h₂⟩
    exact ⟨isQuadrilateral h₀ h₂, inter_nonempty h₀.le h₂.le⟩

/-- 線分の面積（2 次元のユークリッド Hausdorff 測度）は 0。 -/
theorem area_segment (X Y : Space) : μHE[2] (segment ℝ X Y) = 0 := by
  have hdim : dimH (segment ℝ X Y) < (2 : NNReal) := by
    rw [← convexHull_pair, Real.Convex.dimH_eq_finrank_vectorSpan (convex_convexHull ℝ _)
        (convexHull_nonempty_iff.2 (by simp)),
      ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    have := collinear_iff_finrank_le_one.1 (collinear_pair ℝ X Y)
    exact_mod_cast (show Module.finrank ℝ (vectorSpan ℝ {X, Y}) < 2 by omega)
  have h0 : (μH[(2 : ℕ)] : Measure Space) (segment ℝ X Y) = 0 := by
    exact_mod_cast hausdorffMeasure_of_dimH_lt hdim
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, h0, smul_zero]

/-- 四角形 XYZW の対角線 XZ，YW が交わるとき，2 つの三角形 XYZ，XZW の共通部分は対角線 XZ に
含まれる（Y と W は直線 XZ に関して反対側にある）。 -/
theorem triangle_inter_subset {X Y Z W : Space} (hY : ¬ Collinear ℝ {X, Y, Z})
    (h : (segment ℝ X Z ∩ segment ℝ Y W).Nonempty) :
    convexHull ℝ {X, Y, Z} ∩ convexHull ℝ {X, Z, W} ⊆ segment ℝ X Z := by
  have hi := affineIndependent_iff_not_collinear_set.2 hY
  -- 対角線の交点 M = bY + dW = X + e XZ→
  obtain ⟨M, hXZ, b, d, hb, hd, hbd, hM⟩ := h
  rw [segment_eq_image'] at hXZ
  obtain ⟨e, -, he⟩ := hXZ
  -- d = 0 なら M = Y が直線 XZ 上にあることになる
  have hd' : 0 < d := by
    refine hd.lt_of_ne ?_
    rintro rfl
    have := (NyushiMath.eq_zero_of_affineIndependent hi (x := b) (y := -e) (by
      simp only [vsub_eq_sub]
      obtain rfl : b = 1 := by linarith
      linear_combination (norm := module) hM - he)).1
    linarith
  rintro p ⟨hp₁, hp₂⟩
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hp₁
  obtain ⟨s', t', -, ht', -, hp⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hp₂
  -- W を消去して XY→ の係数を比べる
  have h0 := (NyushiMath.eq_zero_of_affineIndependent hi (x := d * s + t' * b)
    (y := d * t - d * s' - t' * e) (by
      simp only [vsub_eq_sub]
      obtain rfl : b = 1 - d := by linarith
      linear_combination (norm := module) d • hp + t' • hM - t' • he)).1
  have hs0 : s = 0 := by
    have : d * s = 0 := by nlinarith [mul_nonneg hd hs, mul_nonneg ht' hb]
    exact (mul_eq_zero.1 this).resolve_left hd'.ne'
  rw [segment_eq_image']
  exact ⟨t, ⟨ht, by linarith⟩, by simp [hs0]⟩

/-- 一直線上にない 3 点を頂点とする三角形の面積は有限。 -/
theorem area_triangle_ne_top {X Y Z : Space} (h : ¬ Collinear ℝ {X, Y, Z}) :
    μHE[2] (convexHull ℝ {X, Y, Z}) ≠ ⊤ := by
  have h' : ¬ Collinear ℝ {Y, X, Z} := by rwa [Set.insert_comm]
  refine (ENNReal.toReal_ne_zero.1 ?_).2
  rw [NyushiMath.area_triangle_sin_hausdorff]
  have h₁ := dist_ne_zero.2 (ne₁₂_of_not_collinear h)
  have h₂ := dist_ne_zero.2 (ne₁₃_of_not_collinear h)
  have h₃ := EuclideanGeometry.sin_ne_zero_of_not_collinear h'
  positivity

/-- 対角線 XZ，YW が交わる四角形 XYZW の面積は，対角線 XZ で分けた 2 つの三角形 XYZ，XZW の
面積の和。 -/
theorem area_quadrilateral {X Y Z W : Space} (hY : ¬ Collinear ℝ {X, Y, Z})
    (hW : ¬ Collinear ℝ {X, Z, W}) (h : (segment ℝ X Z ∩ segment ℝ Y W).Nonempty) :
    (μHE[2] (convexHull ℝ {X, Y, Z, W})).toReal =
      (μHE[2] (convexHull ℝ {X, Y, Z})).toReal + (μHE[2] (convexHull ℝ {X, Z, W})).toReal := by
  rw [NyushiMath.convexHull_quadrilateral_eq_union h,
    measure_union₀ (((Set.toFinite _).isCompact_convexHull ℝ).measurableSet.nullMeasurableSet)
      (measure_mono_null (triangle_inter_subset hY h) (area_segment X Z)),
    ENNReal.toReal_add (area_triangle_ne_top hY) (area_triangle_ne_top hW)]

/-- △ABP の面積は ½√(2a² - 2a + 2)（|AB→|² = 3，|AP→|² = a² + 1，AB→·AP→ = a + 1）。 -/
theorem area_APB (a : ℝ) :
    (μHE[2] (convexHull ℝ {A, P a, B})).toReal = √(2 * a ^ 2 - 2 * a + 2) / 2 := by
  rw [NyushiMath.area_triangle_inner_hausdorff, NyushiMath.norm_sq_eq_fin_three,
    NyushiMath.norm_sq_eq_fin_three, NyushiMath.inner_eq_fin_three]
  congr 2
  simp [A, B, P]
  ring

open RealInnerProductSpace in
/-- PQ の中点は直線 AB 上にある（AQ→ = a AB→ - AP→）ので，AB を底辺とみた高さが等しく，
△ABQ の面積は △ABP の面積に等しい。 -/
theorem area_ABQ (a : ℝ) :
    (μHE[2] (convexHull ℝ {A, B, Q a})).toReal = (μHE[2] (convexHull ℝ {A, P a, B})).toReal := by
  have hQ : Q a - A = a • (B - A) - (P a - A) := by
    simp only [A, B, P, Q, NyushiMath.vec_smul_fin_three, NyushiMath.vec_sub_fin_three,
      NyushiMath.vec_eq_iff_fin_three]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  rw [NyushiMath.area_triangle_inner_hausdorff, NyushiMath.area_triangle_inner_hausdorff, hQ]
  congr 2
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left (a • (B - A)),
    inner_sub_right _ (a • (B - A)), real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (B - A) (P a - A)]
  ring

/-- (3) a が (2) の条件を満たすとき，四角形 APBQ の面積は √(2a² - 2a + 2)。 -/
theorem part3 (a : ℝ) (h : Condition a) : area a = √(2 * a ^ 2 - 2 * a + 2) := by
  obtain ⟨⟨⟨hAPB, -, hBQA, -⟩, -⟩, hX⟩ := h
  rw [area, area_quadrilateral hAPB (by rwa [Set.insert_comm, Set.pair_comm A]) hX,
    area_ABQ, area_APB]
  ring

namespace Alt.PlaneEquation

/-- 平面 ABP の方程式は x + (a - 1)y + az = a。 -/
theorem plane_eq (a : ℝ) :
    (plane a : Set Space) = {X | 1 * X 0 + (a - 1) * X 1 + a * X 2 + -a = 0} := by
  refine NyushiMath.affineSpan_eq_setOf_fin_three (by simp)
    (affineIndependent_iff_not_collinear_set.2 (not_collinear_of_cross (by simp [A, B, P])))
    ?_ ?_ ?_ <;> simp [A, B, P]

/-- 直線 ℓ の方程式は x = 0，y + z = 2。 -/
theorem ℓ_eq : (ℓ : Set Space) = {X | X 0 = 0 ∧ X 1 + X 2 = 2} := by
  ext X
  rw [SetLike.mem_coe, mem_ℓ_iff]
  constructor
  · rintro ⟨u, rfl⟩
    simp
  · rintro ⟨h₁, h₂⟩
    exact ⟨X 2 / 2, NyushiMath.eq_vec_iff_fin_three.2 ⟨h₁, by linarith, by linarith⟩⟩

/-- (1) 別解（平面の方程式）：平面 ABP の方程式 x + (a - 1)y + az = a と直線 ℓ の方程式 x = 0，
y + z = 2 を連立して，交点 Q はただ 1 つあり，その座標は (0, a, 2 - a)。 -/
theorem part1 (a : ℝ) : (plane a : Set Space) ∩ ℓ = {!₂[0, a, 2 - a]} := by
  ext X
  rw [plane_eq, ℓ_eq, Set.mem_singleton_iff, NyushiMath.eq_vec_iff_fin_three]
  constructor
  · rintro ⟨h, h₁, h₂⟩
    have h : 1 * X 0 + (a - 1) * X 1 + a * X 2 + -a = 0 := h
    have hy : X 1 = a := by linear_combination a * h₂ + h₁ - h
    exact ⟨h₁, hy, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, h₁, by rw [h₂, h₃]; ring⟩
    change 1 * X 0 + (a - 1) * X 1 + a * X 2 + -a = 0
    rw [h₁, h₂, h₃]
    ring

end Alt.PlaneEquation

namespace Alt.Diagonal

open RealInnerProductSpace in
/-- 対角線 XZ，YW が交わる四角形 XYZW の面積は，対角線のベクトル XZ→，YW→ の張る三角形の面積
½√(|XZ→|²|YW→|² - (XZ→·YW→)²) に等しい。YW を交点が d : b（b + d = 1）に内分するとき，
△XYZ，△XZW の面積はそれぞれその d 倍，b 倍。 -/
theorem area_quadrilateral_diagonal {X Y Z W : Space} (hY : ¬ Collinear ℝ {X, Y, Z})
    (hW : ¬ Collinear ℝ {X, Z, W}) (h : (segment ℝ X Z ∩ segment ℝ Y W).Nonempty) :
    (μHE[2] (convexHull ℝ {X, Y, Z, W})).toReal =
      √(‖Z - X‖ ^ 2 * ‖W - Y‖ ^ 2 - ⟪Z - X, W - Y⟫ ^ 2) / 2 := by
  rw [area_quadrilateral hY hW h, NyushiMath.area_triangle_inner_hausdorff,
    NyushiMath.area_triangle_inner_hausdorff]
  obtain ⟨M, hXZ, b, d, hb, hd, hbd, hM⟩ := h
  rw [segment_eq_image'] at hXZ
  obtain ⟨e, -, he⟩ := hXZ
  obtain rfl : b = 1 - d := by linarith
  have hYX : Y - X = e • (Z - X) - d • (W - Y) := by
    linear_combination (norm := module) hM - he
  have hWX : W - X = e • (Z - X) + (1 - d) • (W - Y) := by
    linear_combination (norm := module) hM - he
  rw [hYX, hWX]
  generalize Z - X = u, W - Y = v
  have h₁ : ‖e • u - d • v‖ ^ 2 * ‖u‖ ^ 2 - ⟪e • u - d • v, u⟫ ^ 2 =
      d ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
    ring
  have h₂ : ‖u‖ ^ 2 * ‖e • u + (1 - d) • v‖ ^ 2 - ⟪u, e • u + (1 - d) • v⟫ ^ 2 =
      (1 - d) ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm u v]
    ring
  rw [h₁, h₂, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd,
    Real.sqrt_sq hb]
  ring

/-- (3) 別解（対角線のベクトル）：四角形 APBQ の面積は，対角線のベクトル AB→ = (1, 1, -1)，
PQ→ = (-a, a, 2 - a) の張る三角形の面積に等しく，√(2a² - 2a + 2)。 -/
theorem part3 (a : ℝ) (h : Condition a) : area a = √(2 * a ^ 2 - 2 * a + 2) := by
  obtain ⟨⟨⟨hAPB, -, hBQA, -⟩, -⟩, hX⟩ := h
  rw [area, area_quadrilateral_diagonal hAPB
    (by rwa [Set.insert_comm, Set.pair_comm A]) hX,
    NyushiMath.norm_sq_eq_fin_three, NyushiMath.norm_sq_eq_fin_three,
    NyushiMath.inner_eq_fin_three]
  have h4 : ((B - A) 0 ^ 2 + (B - A) 1 ^ 2 + (B - A) 2 ^ 2) *
        ((Q a - P a) 0 ^ 2 + (Q a - P a) 1 ^ 2 + (Q a - P a) 2 ^ 2) -
      ((B - A) 0 * (Q a - P a) 0 + (B - A) 1 * (Q a - P a) 1 + (B - A) 2 * (Q a - P a) 2) ^ 2 =
      2 ^ 2 * (2 * a ^ 2 - 2 * a + 2) := by
    simp [A, B, P, Q]
    ring
  rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

end Alt.Diagonal

end NyushiMath.Waseda.Y2026.SciEng.Problem03
