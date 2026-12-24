module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Area
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Vector

/-!
# 三角形の面積・正弦定理・成立条件

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 三角形の面積公式 S = ½|x₁y₂ - x₂y₁|。原点 O と 2点 (x₁, y₁), (x₂, y₂) の形で示し，
  一般の3点 A, B, C は平行移動で AB→ = (x₁, y₁), AC→ = (x₂, y₂) の場合に帰着する。
  `ℝ × ℝ` で示し，座標平面 `EuclideanSpace ℝ (Fin 2)` の形（`_fin_two`）はそれを移して導く。
  三角形は3頂点の凸包 `convexHull`，面積は `volume` で表す。
- 三角形の面積公式 S = ½ AB · AC sin A，S = ½√(|AB→|²|AC→|² - (AB→·AC→)²)，
  正三角形の面積 S = (√3/4)a²，ヘロンの公式 S = √(s(s - a)(s - b)(s - c))，
  S = ½ × 底辺 × 高さ（高さは頂点と対辺の直線との距離で，AB sin B に等しい）。
  ½ AB · AC sin A，ベクトルの形，½ × 底辺 × 高さは，平面・空間の三角形をまとめて扱うため，
  有限次元の内積空間 `E` で面積を 2 次元のユークリッド Hausdorff 測度 `μHE[2]` として示し
  （`area_triangle_sin_hausdorff` など），座標平面 `EuclideanSpace ℝ (Fin 2)` の `volume` の形は
  その場合として導く。
  Mathlib には三角形（`Affine.Triangle`）の体積 `Affine.Simplex.volume` についての
  `Affine.Triangle.volume_eq_mul_sin` やヘロンの公式があり，S = ½ AB · AC sin A はそれを凸包の面積に
  書き直して示す（3点が一直線上にある場合も含める）。
- 平行四辺形の面積公式 S = |x₁y₂ - x₂y₁|，S = √(|AB→|²|AD→|² - (AB→·AD→)²) と，
  長方形の面積 S = AB · BC。平行四辺形は4頂点の凸包で表し，単位正方形の線形写像による像として示す。
  ベクトルの形は，平面・空間の平行四辺形をまとめて扱うため，内積空間 `E` で面積を `μHE[2]` として
  示し（`area_parallelogram_inner_hausdorff`），座標平面の `volume` の形はその場合として導く。
- 空間の三角形・平行四辺形の面積と外積：△ABC = ½|AB→ × AC→|，平行四辺形 ABCD = |AB→ × AD→|。ベクトルの
  形をラグランジュの恒等式（Mathlib の `cross_dot_cross`）で書き直して示す。
- 正弦定理 a = 2R sin A：外接円を，中心（平面 ABC 上にあり3頂点から等距離の点）と半径（その距離）で与える形。
  Mathlib の正弦定理 `Affine.Triangle.dist_div_sin_angle_eq_two_mul_circumradius` は外接円の半径を
  `circumradius` で書いているので，それを書き直して示す。平面・空間の三角形をまとめて内積空間 `E` で示し，
  座標平面では中心についての条件が等距離だけになる。
- 3点が一直線上にある条件：座標平面の3点 A, B, C が一直線上にある ⟺ AB→ × AC→ = 0
  （(a, b) × (c, d) = ad - bc）。三角形をなす（アフィン独立）⟺ AB→ × AC→ ≠ 0。A = O の形，`ℝ × ℝ` の形，
  点集合 S のどの3点も外積が 0 の形。Mathlib にあるのは `Fin 3 → F` の外積と1次独立の関係
  （`crossProduct_ne_zero_iff_linearIndependent`）で，平面の座標で書いた形はない。
- 三角形の面積と内接円の半径 S = ½ r(a + b + c)（r = 2S/(a + b + c)）。内接円は「3辺のそれぞれに，
  その辺上の点で接する円」（辺を含む直線との共有点がただ1つで，それが辺上にある）として書く。
- 三角形の内接円の存在：一直線上にない3点を頂点とする三角形には，3辺のそれぞれにその辺上の点で接する円が
  ある。Mathlib の `Affine.Simplex.insphere` と接点 `touchpoint` についての定理を，辺を含む直線との共有点が
  ただ1つで，それが辺上にあるという形に書き直して示す。平面・空間の三角形をまとめて内積空間 `E` で示す。
- 三角形の成立条件：3辺の長さが x, y, z の三角形が存在する ⟺ x < y + z，y < z + x，z < x + y。
  三角形は一直線上にない3点（`AffineIndependent ℝ ![A, B, C]`）で表す。⇒ は Mathlib の
  `dist_lt_dist_add_dist_iff`（等号は3点が一直線上にあるときだけ）から，⇐ は直交する単位ベクトル
  u, v で C = 0，B = xu，A = pu + qv（p = (x² + y² - z²)/(2x)，q = √(y² - p²)）とおいて示す。
  ⇒ は内積空間 `E` で，⇐ は 2 次元以上の内積空間で成り立つ。
- 2辺の長さとその間の角を与えた三角形の存在：b, c > 0，0 ≤ θ ≤ π なら AB = c，AC = b，∠BAC = θ と
  なる3点がある。A = 0，B = cu，C = b(cos θ u + sin θ v) とおく。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Pointwise

/-- 三角形の面積公式：原点 O と 2点 P(x₁, y₁), Q(x₂, y₂) を頂点とする三角形の面積は
½|x₁y₂ - x₂y₁|。`area_triangle` で A = O の場合だが，証明ではこちらを先に示し，
平行移動で `area_triangle` を導く。 -/
theorem area_triangle_origin (P Q : ℝ × ℝ) :
    (volume (convexHull ℝ {0, P, Q})).toReal = |P.1 * Q.2 - Q.1 * P.2| / 2 := by
  -- 基準三角形 (0, 0), (1, 0), (0, 1) の面積は 1/2：
  -- 0 ≤ x ≤ 1, 0 ≤ y ≤ 1 - x の部分として積分する。
  have hunit : (volume (convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (0, 1)})).toReal = 1 / 2 := by
    have hT : convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (0, 1)} =
        {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (1 - p.1)} := by
      apply Subset.antisymm
      -- 右辺は3頂点を含む凸集合。
      · refine convexHull_min ?_
          fun p ⟨⟨hp₁, _⟩, hp₂, hp₃⟩ q ⟨⟨hq₁, _⟩, hq₂, hq₃⟩ a b ha hb hab ↦ ?_
        · rintro p (rfl | rfl | rfl) <;> norm_num
        · simp only [mem_ofPred_eq, mem_Icc, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
            nlinarith [mul_nonneg ha hp₁, mul_nonneg hb hq₁, mul_nonneg ha hp₂, mul_nonneg hb hq₂,
              mul_le_mul_of_nonneg_left hp₃ ha, mul_le_mul_of_nonneg_left hq₃ hb]
      -- (x, y) = (1 - x - y)(0, 0) + x(1, 0) + y(0, 1) と3頂点の凸結合で書ける。
      · rintro ⟨x, y⟩ ⟨⟨hx, -⟩, hy, hxy⟩
        have := (convex_convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (0, 1)}).sum_mem (t := Finset.univ)
          (w := ![1 - x - y, x, y]) (z := ![0, (1, 0), (0, 1)])
          (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
          (by simp [Fin.sum_univ_three]; ring)
          (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
        simpa [Fin.sum_univ_three] using this
    rw [hT, area_between (f := fun _ ↦ 0) (g := fun x ↦ 1 - x)
      zero_le_one continuous_const.integrableOn_Icc
      (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).integrableOn_Icc (fun x hx ↦ by simp [hx.2])]
    simp only [sub_zero]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id]
    norm_num
  -- 基本ベクトルを OP→, OQ→ に移す線形写像 L で，基準三角形の像になる。
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight P + (LinearMap.snd ℝ ℝ ℝ).smulRight Q with hL
  have hdet : LinearMap.det L = P.1 * Q.2 - Q.1 * P.2 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
  have h : convexHull ℝ {0, P, Q} = L '' convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (0, 1)} := by
    rw [LinearMap.image_convexHull]
    simp [Set.image_insert_eq, hL]
  rw [h, Measure.addHaar_image_linearMap, ENNReal.toReal_mul, hdet,
    ENNReal.toReal_ofReal (abs_nonneg _), hunit]
  ring

/-- 三角形の面積公式：3点 A, B, C を頂点とする三角形の面積は，
AB→ = (x₁, y₁), AC→ = (x₂, y₂) として ½|x₁y₂ - x₂y₁|。 -/
theorem area_triangle (A B C : ℝ × ℝ) :
    (volume (convexHull ℝ {A, B, C})).toReal =
      |(B.1 - A.1) * (C.2 - A.2) - (C.1 - A.1) * (B.2 - A.2)| / 2 := by
  -- A を原点に移す平行移動で，O と AB→, AC→ の終点を頂点とする三角形に帰着する。
  have h : convexHull ℝ {A, B, C} = A +ᵥ convexHull ℝ {0, B - A, C - A} := by
    rw [← convexHull_vadd]
    simp [Set.vadd_set_insert]
  rw [h, measure_vadd, area_triangle_origin]
  simp

/-- 三角形の面積公式（座標平面 `EuclideanSpace ℝ (Fin 2)`）：3点 A, B, C を頂点とする三角形の面積は，
AB→ = (x₁, y₁), AC→ = (x₂, y₂) として ½|x₁y₂ - x₂y₁|。`area_triangle` を
`volume_convexHull_triangle_toLp_fin_two` で座標平面に移したもの。 -/
theorem area_triangle_fin_two (A B C : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ {A, B, C})).toReal =
      |(B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)| / 2 := by
  have e (X : EuclideanSpace ℝ (Fin 2)) : !₂[X 0, X 1] = X := by
    ext i
    fin_cases i <;> rfl
  have h := volume_convexHull_triangle_toLp_fin_two (A 0, A 1) (B 0, B 1) (C 0, C 1)
  simp only [e] at h
  rw [← h, area_triangle]

/-- 三角形の面積公式（座標平面 `EuclideanSpace ℝ (Fin 2)`）：原点 O と 2点 B(x₁, y₁), C(x₂, y₂) を
頂点とする三角形の面積は ½|x₁y₂ - x₂y₁|。`area_triangle_fin_two` で A = O の場合。 -/
theorem area_triangle_origin_fin_two (B C : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ {0, B, C})).toReal = |B 0 * C 1 - C 0 * B 1| / 2 := by
  simp [area_triangle_fin_two]

section Hausdorff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

open EuclideanGeometry in
/-- 三角形の面積公式：平面・空間の3点 A, B, C を頂点とする三角形の面積（2 次元のユークリッド
Hausdorff 測度 `μHE[2]`）は ½ AB · AC sin A。3点が一直線上になければ Mathlib の
`Affine.Triangle.volume_eq_mul_sin`（三角形の体積 `Affine.Simplex.volume` は凸包の `μHE[2]` に
等しい）。一直線上にあれば，凸包は直線に含まれる（Hausdorff 次元が 1 以下）ので面積 0 で，
右辺も 0。 -/
theorem area_triangle_sin_hausdorff (A B C : E) :
    (μHE[2] (convexHull ℝ {A, B, C})).toReal = dist A B * dist A C * Real.sin (∠ B A C) / 2 := by
  have hset : ({A, B, C} : Set E) = {B, A, C} := Set.insert_comm _ _ _
  by_cases hcol : Collinear ℝ ({B, A, C} : Set E)
  · -- 3点が一直線上にあれば，凸包の Hausdorff 次元は 1 以下で，面積 0。
    -- 右辺も B = A，C = A，sin A = 0 のいずれかで 0。
    have hdim : dimH (convexHull ℝ {A, B, C} : Set E) < (2 : NNReal) := by
      rw [Real.Convex.dimH_eq_finrank_vectorSpan (convex_convexHull ℝ _) (by simp),
        ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      have h1 := collinear_iff_finrank_le_one.mp (hset ▸ hcol)
      exact_mod_cast (show Module.finrank ℝ (vectorSpan ℝ ({A, B, C} : Set E)) < 2 by omega)
    have h0 : (μH[(2 : ℕ)] : Measure E) (convexHull ℝ {A, B, C}) = 0 := by
      exact_mod_cast hausdorffMeasure_of_dimH_lt hdim
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, h0, smul_zero,
      ENNReal.toReal_zero]
    rcases collinear_iff_eq_or_eq_or_sin_eq_zero.mp hcol with h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
  · -- 3点が一直線上になければ三角形 BAC で，Mathlib の S = ½ BA · AC sin A を使う。
    let t : Affine.Triangle ℝ E := ⟨![B, A, C], affineIndependent_iff_not_collinear_set.mpr hcol⟩
    have h := t.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
    have hr : Set.range t.points = {A, B, C} := by
      simp only [t, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.union_singleton]
      ext
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      ← Affine.Simplex.convexHull_eq_closedInterior, hr] at h
    rw [← measureReal_def, h]
    simp [t, dist_comm A B]
    ring

open RealInnerProductSpace in
/-- 三角形の面積公式（ベクトル）：平面・空間の3点 A, B, C を頂点とする三角形の面積
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は ½√(|AB→|²|AC→|² - (AB→·AC→)²)。
`area_triangle_sin_hausdorff` の sin A を内積で表した形。 -/
theorem area_triangle_inner_hausdorff (A B C : E) :
    (μHE[2] (convexHull ℝ {A, B, C})).toReal =
      √(‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - ⟪B - A, C - A⟫ ^ 2) / 2 := by
  rw [area_triangle_sin_hausdorff, EuclideanGeometry.angle, dist_comm A B, dist_comm A C,
    dist_eq_norm, dist_eq_norm, vsub_eq_sub, vsub_eq_sub, mul_comm (_ * _),
    InnerProductGeometry.sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open EuclideanGeometry in
/-- 三角形の高さ：平面・空間の3点 A, B, C（B ≠ C）について，A から直線 BC に下ろした垂線の長さ
（A と直線 BC の距離）は AB sin B。 -/
theorem infDist_line_eq_dist_mul_sin (A : E) {B C : E} (hBC : B ≠ C) :
    Metric.infDist A (line[ℝ, B, C] : Set E) = dist A B * Real.sin (∠ A B C) := by
  rw [← dist_orthogonalProjection_eq_infDist, mul_comm]
  exact dist_orthogonalProjection_eq_sin_mul_dist_of_collinear A
    (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C)
    (collinear_insert_of_mem_affineSpan_pair (orthogonalProjection_mem _)) hBC

open EuclideanGeometry in
/-- 三角形の面積 = ½ × 底辺 × 高さ：平面・空間の3点 A, B, C を頂点とする三角形の面積
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は ½ BC · d（d は A と直線 BC の距離）。
B ≠ C なら，A から直線 BC に下ろした垂線の長さ d は AB sin B で，`area_triangle_sin_hausdorff`。
B = C なら両辺とも 0。 -/
theorem area_triangle_infDist_hausdorff (A B C : E) :
    (μHE[2] (convexHull ℝ {A, B, C})).toReal =
      dist B C * Metric.infDist A (line[ℝ, B, C] : Set E) / 2 := by
  rcases eq_or_ne B C with rfl | hBC
  · rw [dist_self, zero_mul, zero_div, area_triangle_sin_hausdorff]
    rcases eq_or_ne A B with rfl | hAB
    · simp
    · rw [angle_self_of_ne hAB.symm]
      simp
  · rw [infDist_line_eq_dist_mul_sin A hBC,
      show ({A, B, C} : Set E) = {B, A, C} from Set.insert_comm _ _ _,
      area_triangle_sin_hausdorff, dist_comm B A]
    ring

end Hausdorff

open EuclideanGeometry in
/-- 三角形の面積公式：座標平面上の3点 A, B, C を頂点とする三角形の面積は ½ AB · AC sin A。
`area_triangle_sin_hausdorff` で E が座標平面の場合（座標平面では `μHE[2]` は `volume`）。 -/
theorem area_triangle_sin (A B C : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ {A, B, C})).toReal = dist A B * dist A C * Real.sin (∠ B A C) / 2 := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, area_triangle_sin_hausdorff]

open RealInnerProductSpace in
/-- 三角形の面積公式（ベクトル）：座標平面上の3点 A, B, C を頂点とする三角形の面積は
½√(|AB→|²|AC→|² - (AB→·AC→)²)。`area_triangle_inner_hausdorff` で E が座標平面の場合
（座標平面では `μHE[2]` は `volume`）。 -/
theorem area_triangle_inner (A B C : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ {A, B, C})).toReal =
      √(‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - ⟪B - A, C - A⟫ ^ 2) / 2 := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, area_triangle_inner_hausdorff]

/-- 三角形の面積 = ½ × 底辺 × 高さ：座標平面上の3点 A, B, C を頂点とする三角形の面積は
½ BC · d（d は A と直線 BC の距離）。`area_triangle_infDist_hausdorff` で E が座標平面の場合
（座標平面では `μHE[2]` は `volume`）。 -/
theorem area_triangle_infDist (A B C : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ {A, B, C})).toReal =
      dist B C * Metric.infDist A (line[ℝ, B, C] : Set (EuclideanSpace ℝ (Fin 2))) / 2 := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, area_triangle_infDist_hausdorff]

open RealInnerProductSpace in
/-- 正三角形の面積：座標平面上の1辺 a の正三角形 ABC の面積は (√3/4)a²。
`area_triangle_inner` で |AB→| = |AC→| = a，AB→·AC→ = a²/2 の場合。 -/
theorem area_equilateral (A B C : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (hAB : dist A B = a)
    (hBC : dist B C = a) (hCA : dist C A = a) :
    (volume (convexHull ℝ {A, B, C})).toReal = √3 / 4 * a ^ 2 := by
  have ha : 0 ≤ a := hAB ▸ dist_nonneg
  have hb : ‖B - A‖ = a := by rw [← dist_eq_norm, dist_comm, hAB]
  have hc : ‖C - A‖ = a := by rw [← dist_eq_norm, hCA]
  rw [area_triangle_inner, hb, hc,
    show ⟪B - A, C - A⟫ = a ^ 2 / 2 from inner_vsub_vsub_of_equilateral hAB hBC hCA,
    show a ^ 2 * a ^ 2 - (a ^ 2 / 2) ^ 2 = (√3 / 2 * a ^ 2) ^ 2 by
      linear_combination -a ^ 4 / 4 * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
    Real.sqrt_sq (by positivity)]
  ring

open EuclideanGeometry in
/-- ヘロンの公式：座標平面上の3点 A, B, C を頂点とする三角形の面積は，BC = a，CA = b，AB = c，
s = (a + b + c)/2 として √(s(s - a)(s - b)(s - c))。`area_triangle_sin` の ½ AB · AC sin A を
Mathlib の `EuclideanGeometry.mul_sin_eq_sqrt_mul_sub_mul_sub_mul_sub` で書き直した形。 -/
theorem area_triangle_heron (A B C : EuclideanSpace ℝ (Fin 2)) {a b c : ℝ} (hBC : dist B C = a)
    (hCA : dist C A = b) (hAB : dist A B = c) :
    (volume (convexHull ℝ {A, B, C})).toReal =
      √((a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) *
        ((a + b + c) / 2 - c)) := by
  have h := mul_sin_eq_sqrt_mul_sub_mul_sub_mul_sub B A C
  rw [dist_comm B A, hAB, dist_comm A C, hCA, hBC] at h
  rw [area_triangle_sin, hAB, dist_comm A C, hCA]
  convert h using 2 <;> ring

/-- 平行四辺形の面積公式：原点 O と 2点 P(x₁, y₁), Q(x₂, y₂) に対し，O, P, P + Q, Q を頂点とする
平行四辺形の面積は |x₁y₂ - x₂y₁|。`area_parallelogram` で A = O の場合だが，証明ではこちらを先に示し，
平行移動で `area_parallelogram` を導く。 -/
theorem area_parallelogram_origin (P Q : ℝ × ℝ) :
    (volume (convexHull ℝ {0, P, P + Q, Q})).toReal = |P.1 * Q.2 - Q.1 * P.2| := by
  -- 基準の正方形 (0, 0), (1, 0), (1, 1), (0, 1) は [0, 1] × [0, 1] で，面積は 1。
  have hunit :
      (volume (convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (1, 0) + (0, 1), (0, 1)})).toReal = 1 := by
    have hS : convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (1, 0) + (0, 1), (0, 1)} =
        Icc 0 1 ×ˢ Icc 0 1 := by
      have h4 : ({(0 : ℝ × ℝ), (1, 0), (1, 0) + (0, 1), (0, 1)} : Set (ℝ × ℝ)) =
          ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ) := by
        ext ⟨x, y⟩
        simp only [mem_insert_iff, mem_singleton_iff, mem_prod, Prod.ext_iff, Prod.fst_zero,
          Prod.snd_zero, Prod.fst_add, Prod.snd_add]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
        · rintro ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num
      rw [h4, convexHull_prod, convexHull_pair, segment_eq_Icc zero_le_one]
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  -- 基本ベクトルを OP→, OQ→ に移す線形写像 L で，基準の正方形の像になる。
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight P + (LinearMap.snd ℝ ℝ ℝ).smulRight Q with hL
  have hdet : LinearMap.det L = P.1 * Q.2 - Q.1 * P.2 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
  have h : convexHull ℝ {0, P, P + Q, Q} =
      L '' convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (1, 0) + (0, 1), (0, 1)} := by
    rw [LinearMap.image_convexHull]
    simp [Set.image_insert_eq, hL]
  rw [h, Measure.addHaar_image_linearMap, ENNReal.toReal_mul, hdet,
    ENNReal.toReal_ofReal (abs_nonneg _), hunit, mul_one]

/-- 平行四辺形の面積公式：AB→ = DC→ である 4点 A, B, C, D を頂点とする平行四辺形 ABCD の面積は，
AB→ = (x₁, y₁), AD→ = (x₂, y₂) として |x₁y₂ - x₂y₁|。 -/
theorem area_parallelogram (A B C D : ℝ × ℝ) (h : B - A = C - D) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      |(B.1 - A.1) * (D.2 - A.2) - (D.1 - A.1) * (B.2 - A.2)| := by
  -- AC→ = AB→ + AD→ なので，A を原点に移す平行移動で O, AB→, AB→ + AD→, AD→ を頂点とする
  -- 平行四辺形に帰着する。
  have hC : C - A = (B - A) + (D - A) := by rw [h]; abel
  have hs : convexHull ℝ {A, B, C, D} =
      A +ᵥ convexHull ℝ {0, B - A, (B - A) + (D - A), D - A} := by
    rw [← convexHull_vadd, ← hC]
    simp [Set.vadd_set_insert]
  rw [hs, measure_vadd, area_parallelogram_origin]
  simp

open RealInnerProductSpace in
/-- 平行四辺形の面積公式（ベクトル）：平面・空間で AB→ = DC→ である 4点 A, B, C, D を頂点とする
平行四辺形 ABCD の面積（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）は
√(|AB→|²|AD→|² - (AB→·AD→)²)。基準の正方形（面積 1）を (x, y) ↦ A + x AB→ + y AD→ で移した像で，
面積の倍率の2乗は AB→, AD→ のグラム行列式。A, B, D が一直線上にある場合（面積 0）も含む。 -/
theorem area_parallelogram_inner_hausdorff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (A B C D : E) (h : B - A = C - D) :
    (μHE[2] (convexHull ℝ {A, B, C, D})).toReal =
      √(‖B - A‖ ^ 2 * ‖D - A‖ ^ 2 - ⟪B - A, D - A⟫ ^ 2) := by
  -- 座標平面の点 (x, y) を A + x AB→ + y AD→ に移すアフィン写像 f で，基準の正方形の像になる。
  set L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap.smulRight (B - A) +
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap.smulRight (D - A)
    with hL
  set f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E := L.toAffineMap + AffineMap.const ℝ _ A with hf
  have himg : convexHull ℝ {A, B, C, D} =
      f '' convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]} := by
    have hC : C = B - A + (D - A) + A := by rw [h]; abel
    rw [AffineMap.image_convexHull]
    simp [Set.image_insert_eq, hf, hL, ← hC]
  have hunit : volume (convexHull ℝ
      {(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0], !₂[1, 1], !₂[0, 1]}) = 1 := by
    have h1 := area_parallelogram (0, 0) (1, 0) (1, 1) (0, 1) (by simp)
    rw [volume_convexHull_toLp_fin_two] at h1
    simpa [Set.image_insert_eq, ENNReal.toReal_eq_one_iff] using h1
  -- f による面積の倍率 k は，k² = |AB→|²|AD→|² - (AB→·AD→)²（AB→, AD→ のグラム行列式）。
  have hdet : L.normDet ^ 2 = ‖B - A‖ ^ 2 * ‖D - A‖ ^ 2 - ⟪B - A, D - A⟫ ^ 2 := by
    have h0 : L (EuclideanSpace.basisFun (Fin 2) ℝ 0) = B - A := by simp [hL]
    have h1 : L (EuclideanSpace.basisFun (Fin 2) ℝ 1) = D - A := by simp [hL]
    have hgram := L.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
    rw [Matrix.det_fin_two] at hgram
    simp only [Matrix.gram_apply, h0, h1, real_inner_self_eq_norm_sq,
      real_inner_comm (B - A) (D - A), RCLike.ofReal_real_eq_id, id_eq] at hgram
    rw [hgram]
    ring
  have hlin : f.linear = L := by simp [hf]
  have key := f.euclideanHausdorffMeasure_image
    (convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]})
  rw [finrank_euclideanSpace_fin, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hunit,
    mul_one, hlin] at key
  rw [himg, key, ENNReal.toReal_ofReal L.normDet_nonneg, ← hdet, Real.sqrt_sq L.normDet_nonneg]

open RealInnerProductSpace in
/-- 平行四辺形の面積公式（ベクトル）：座標平面上で AB→ = DC→ である 4点 A, B, C, D を頂点とする
平行四辺形 ABCD の面積は √(|AB→|²|AD→|² - (AB→·AD→)²)。`area_parallelogram_inner_hausdorff` で
E が座標平面の場合（座標平面では `μHE[2]` は `volume`）。 -/
theorem area_parallelogram_inner (A B C D : EuclideanSpace ℝ (Fin 2)) (h : B - A = C - D) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      √(‖B - A‖ ^ 2 * ‖D - A‖ ^ 2 - ⟪B - A, D - A⟫ ^ 2) := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    area_parallelogram_inner_hausdorff A B C D h]

open RealInnerProductSpace in
/-- 長方形の面積：座標平面上で AB→ = DC→，AB→ ⊥ BC→ である 4点 A, B, C, D を頂点とする
長方形 ABCD の面積は AB · BC。`area_parallelogram_inner` で AB→·AD→ = 0 の場合。 -/
theorem area_rectangle (A B C D : EuclideanSpace ℝ (Fin 2)) (h : B - A = C - D)
    (horth : ⟪B - A, C - B⟫ = 0) :
    (volume (convexHull ℝ {A, B, C, D})).toReal = dist A B * dist B C := by
  -- AD→ = BC→ なので AB→·AD→ = 0。
  have hD : D - A = C - B := by linear_combination (norm := module) h
  rw [area_parallelogram_inner A B C D h, hD, horth, dist_comm A B, dist_eq_norm, dist_comm B C,
    dist_eq_norm, ← mul_pow, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]

/-! ### 空間の三角形・平行四辺形の面積と外積 -/

/-- 平行四辺形の面積公式（外積）：空間で AB→ = DC→ である 4点 A, B, C, D を頂点とする平行四辺形 ABCD の面積は
|AB→ × AD→|。`area_parallelogram_inner_hausdorff` で E が座標空間の場合を，ラグランジュの恒等式
|u × v|² = |u|²|v|² - (u·v)²（Mathlib の `cross_dot_cross`）で書き直したもの。 -/
theorem area_parallelogram_cross_hausdorff (A B C D : EuclideanSpace ℝ (Fin 3))
    (h : B - A = C - D) :
    (μHE[2] (convexHull ℝ {A, B, C, D})).toReal =
      ‖(WithLp.toLp 2 (crossProduct (B - A).ofLp (D - A).ofLp) : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [area_parallelogram_inner_hausdorff A B C D h, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, norm_eq_sqrt_real_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, cross_dot_cross]
  congr 1
  rw [dotProduct_comm (B - A).ofLp (D - A).ofLp]
  ring

/-- 三角形の面積公式（外積）：空間の 3点 A, B, C を頂点とする三角形の面積は ½|AB→ × AC→|。
`area_triangle_inner_hausdorff` で E が座標空間の場合を，ラグランジュの恒等式
|u × v|² = |u|²|v|² - (u·v)²（Mathlib の `cross_dot_cross`）で書き直したもの。 -/
theorem area_triangle_cross_hausdorff (A B C : EuclideanSpace ℝ (Fin 3)) :
    (μHE[2] (convexHull ℝ {A, B, C})).toReal =
      ‖(WithLp.toLp 2 (crossProduct (B - A).ofLp (C - A).ofLp) :
        EuclideanSpace ℝ (Fin 3))‖ / 2 := by
  rw [area_triangle_inner_hausdorff, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, norm_eq_sqrt_real_inner]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, cross_dot_cross]
  congr 2
  rw [dotProduct_comm (B - A).ofLp (C - A).ofLp]
  ring

/-! ### 3点が一直線上にある条件 -/

/-- 3点が一直線上にある条件（外積 = 0）：座標平面の3点 A, B, C が一直線上にある ⟺
AB→ × AC→ = 0。ここで (a, b) × (c, d) = ad - bc。 -/
theorem collinear_iff_cross_eq_zero_fin_two {A B C : EuclideanSpace ℝ (Fin 2)} :
    Collinear ℝ {A, B, C} ↔ (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = 0 := by
  constructor
  -- 一直線上にあれば，AB→ = r v，AC→ = s v と表せる。
  · intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv B (by simp)
    obtain ⟨s, hs⟩ := hv C (by simp)
    rw [hr, hs]
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_right]
    ring
  · intro h0
    by_cases hAB : A = B
    · rw [hAB, Set.insert_eq_of_mem (Set.mem_insert _ _)]
      exact collinear_pair ℝ B C
    -- A ≠ B のとき，AC→ は AB→ の実数倍
    have hp : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 ≠ 0 := by
      intro hp
      refine hAB (PiLp.ext fun i ↦ ?_)
      fin_cases i
      · simp; nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
      · simp; nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
    rw [collinear_iff_of_mem (p₀ := A) (by simp)]
    refine ⟨B - A, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨((B 0 - A 0) * (p 0 - A 0) + (B 1 - A 1) * (p 1 - A 1)) /
        ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2), PiLp.ext fun i ↦ ?_⟩
      fin_cases i
      · simp
        field_simp
        linear_combination -(B 1 - A 1) * h0
      · simp
        field_simp
        linear_combination (B 0 - A 0) * h0

/-- 3点が三角形をなす条件（外積 ≠ 0）：座標平面の3点 A, B, C が一直線上にない（アフィン独立）⟺
AB→ × AC→ ≠ 0。ここで (a, b) × (c, d) = ad - bc。`collinear_iff_cross_eq_zero_fin_two` の否定。 -/
theorem affineIndependent_iff_cross_ne_zero_fin_two {A B C : EuclideanSpace ℝ (Fin 2)} :
    AffineIndependent ℝ ![A, B, C] ↔
      (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_cross_eq_zero_fin_two]

/-- 三角形の3頂点 A, B, C（アフィン独立）について，AB→ × AC→ ≠ 0。
ここで (a, b) × (c, d) = ad - bc。`affineIndependent_iff_cross_ne_zero_fin_two` の ⇒。 -/
theorem cross_ne_zero_of_affineIndependent {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0 :=
  affineIndependent_iff_cross_ne_zero_fin_two.1 hABC

/-- 原点と2点が一直線上にある条件：原点 O と2点 B, C が一直線上にある ⟺ OB→ × OC→ = 0。
ここで (a, b) × (c, d) = ad - bc。`collinear_iff_cross_eq_zero_fin_two` で A = O の場合。 -/
theorem collinear_origin_iff_cross_eq_zero_fin_two {B C : EuclideanSpace ℝ (Fin 2)} :
    Collinear ℝ {0, B, C} ↔ B 0 * C 1 - B 1 * C 0 = 0 := by
  simp [collinear_iff_cross_eq_zero_fin_two]

/-- 原点と2点が三角形をなす条件：原点 O と2点 B, C が一直線上にない（アフィン独立）⟺
OB→ × OC→ ≠ 0。ここで (a, b) × (c, d) = ad - bc。`affineIndependent_iff_cross_ne_zero_fin_two` で
A = O の場合。 -/
theorem affineIndependent_origin_iff_cross_ne_zero_fin_two {B C : EuclideanSpace ℝ (Fin 2)} :
    AffineIndependent ℝ ![0, B, C] ↔ B 0 * C 1 - B 1 * C 0 ≠ 0 := by
  simp [affineIndependent_iff_cross_ne_zero_fin_two]

/-- 点集合が直線 AB 上にあれば一直線上にある（`ℝ × ℝ`）：A ∈ S，B ≠ A で，S のどの点 C も
AB→ × AC→ = 0 を満たすなら，S は一直線上にある。ここで (a, b) × (c, d) = ad - bc。
`collinear_iff_cross_eq_zero`・`collinear_iff_forall_cross_eq_zero` の ⇐ で使う。 -/
theorem collinear_of_forall_cross_eq_zero {S : Set (ℝ × ℝ)} {A B : ℝ × ℝ} (hA : A ∈ S)
    (hAB : A ≠ B) (h : ∀ C ∈ S, (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) = 0) :
    Collinear ℝ S := by
  have hp : (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 ≠ 0 := by
    intro hp
    exact hAB (Prod.ext (by nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)])
      (by nlinarith [sq_nonneg (B.1 - A.1), sq_nonneg (B.2 - A.2)]))
  -- AC→ は AB→ の実数倍（AB→・AC→/|AB→|² 倍）。
  rw [collinear_iff_of_mem hA]
  refine ⟨B - A, fun C hC ↦ ⟨((B.1 - A.1) * (C.1 - A.1) + (B.2 - A.2) * (C.2 - A.2)) /
    ((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2), Prod.ext ?_ ?_⟩⟩
  · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    linear_combination -(B.2 - A.2) * h C hC
  · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    linear_combination (B.1 - A.1) * h C hC

/-- 3点が一直線上にある条件（外積 = 0，`ℝ × ℝ`）：座標平面の3点 A, B, C が一直線上にある ⟺
AB→ × AC→ = 0。ここで (a, b) × (c, d) = ad - bc。`collinear_iff_cross_eq_zero_fin_two` を `ℝ × ℝ` の点で
書いたもの。 -/
theorem collinear_iff_cross_eq_zero {A B C : ℝ × ℝ} :
    Collinear ℝ {A, B, C} ↔ (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) = 0 := by
  constructor
  -- 一直線上にあれば，AB→ = r v，AC→ = s v と表せる。
  · intro h
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 h
    obtain ⟨r, hr⟩ := hv B (by simp)
    obtain ⟨s, hs⟩ := hv C (by simp)
    rw [hr, hs]
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_sub_cancel_right]
    ring
  · intro h0
    by_cases hAB : A = B
    · rw [hAB, Set.insert_eq_of_mem (Set.mem_insert _ _)]
      exact collinear_pair ℝ B C
    refine collinear_of_forall_cross_eq_zero (by simp) hAB ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro C (rfl | rfl | rfl)
    · ring
    · ring
    · exact h0

/-- 点集合が一直線上にある条件（`ℝ × ℝ`）：座標平面の点集合 S が一直線上にある ⟺ S のどの3点
A, B, C も AB→ × AC→ = 0 を満たす。ここで (a, b) × (c, d) = ad - bc。 -/
theorem collinear_iff_forall_cross_eq_zero {S : Set (ℝ × ℝ)} :
    Collinear ℝ S ↔ ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S,
      (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1) = 0 := by
  constructor
  -- 一直線上にあれば，S の3点も一直線上にある。
  · intro h A hA B hB C hC
    refine collinear_iff_cross_eq_zero.1 (h.subset ?_)
    simp [Set.insert_subset_iff, hA, hB, hC]
  -- S の2点 A ≠ B があれば，S は直線 AB 上にある。なければ S は1点以下。
  · intro h
    by_cases hS : ∃ A ∈ S, ∃ B ∈ S, A ≠ B
    · obtain ⟨A, hA, B, hB, hAB⟩ := hS
      exact collinear_of_forall_cross_eq_zero hA hAB (h A hA B hB)
    · push Not at hS
      rcases S.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
      · exact collinear_empty ℝ _
      · exact (collinear_singleton ℝ A).subset fun B hB ↦ (hS A hA B hB).symm

/-! ### 三角形の面積と内接円の半径 -/

open EuclideanGeometry RealInnerProductSpace in
/-- 円 s が辺 XY に辺上の点で接するとき，中心 I，半径 r について，r ≥ 0，
r²|XY→|² = (XY→ × XI→)²（中心と直線 XY の距離が r），XY→・XI→ ≥ 0，YX→・YI→ ≥ 0（接点が X 側にも
Y 側にもはみ出さない）。ここで (a, b) × (c, d) = ad - bc。`area_triangle_eq_inradius` で使う。 -/
theorem tangent_segment_coords {X Y : EuclideanSpace ℝ (Fin 2)}
    {s : Sphere (EuclideanSpace ℝ (Fin 2))}
    (h : ∃ Q ∈ segment ℝ X Y, (line[ℝ, X, Y] : Set _) ∩ s = {Q}) :
    0 ≤ s.radius ∧
    s.radius ^ 2 * ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) =
      ((Y 0 - X 0) * (s.center 1 - X 1) - (Y 1 - X 1) * (s.center 0 - X 0)) ^ 2 ∧
    0 ≤ (Y 0 - X 0) * (s.center 0 - X 0) + (Y 1 - X 1) * (s.center 1 - X 1) ∧
    0 ≤ (X 0 - Y 0) * (s.center 0 - Y 0) + (X 1 - Y 1) * (s.center 1 - Y 1) := by
  obtain ⟨t, ⟨ht₀, ht₁⟩, hd, hp⟩ := (NyushiMath.exists_mem_segment_inter_eq_singleton_iff s).1 h
  have hr : 0 ≤ s.radius := hd ▸ dist_nonneg
  have hd2 : s.radius ^ 2 = ∑ i, (AffineMap.lineMap X Y t i - s.center i) ^ 2 := by
    rw [← hd, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq, sq_abs]
  simp only [AffineMap.lineMap_apply_module, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sub, Pi.star_apply,
    Pi.sub_apply, star_trivial, Fin.sum_univ_two, Fin.isValue] at hp hd2
  -- 接点 X + t(Y - X) について，t|XY|² = XY→・XI→
  have ht : (Y 0 - X 0) * (s.center 0 - X 0) + (Y 1 - X 1) * (s.center 1 - X 1) =
      t * ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) := by linear_combination -hp
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [hd2]
    linear_combination (((1 - t) * X 0 + t * Y 0 - s.center 0) * (Y 0 - X 0) +
      ((1 - t) * X 1 + t * Y 1 - s.center 1) * (Y 1 - X 1)) * hp
  · rw [ht]; positivity
  · have : (X 0 - Y 0) * (s.center 0 - Y 0) + (X 1 - Y 1) * (s.center 1 - Y 1) =
        (1 - t) * ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) := by linear_combination hp
    rw [this]
    exact mul_nonneg (by linarith) (by positivity)

/-- 角の二等分線上の点は角の内側：u→ × v→ ≠ 0 のとき，点 w→ と2直線（u→，v→ の向き）の距離が
等しく（(u→ × w→)²|v→|² = (v→ × w→)²|u→|²），v→・w→ ≥ 0 ならば，w→ は直線 u→ について v→ と
同じ側にある（(u→ × w→)(u→ × v→) ≥ 0）。ここで (a, b) × (c, d) = ad - bc。
`area_triangle_eq_inradius` で，内接円の中心が三角形の内側にあることを示すのに使う。 -/
theorem cross_mul_cross_nonneg {u₀ u₁ v₀ v₁ w₀ w₁ : ℝ} (hΔ : u₀ * v₁ - u₁ * v₀ ≠ 0)
    (hvw : 0 ≤ v₀ * w₀ + v₁ * w₁)
    (heq : (u₀ * w₁ - u₁ * w₀) ^ 2 * (v₀ ^ 2 + v₁ ^ 2) =
      (v₀ * w₁ - v₁ * w₀) ^ 2 * (u₀ ^ 2 + u₁ ^ 2)) :
    0 ≤ (u₀ * w₁ - u₁ * w₀) * (u₀ * v₁ - u₁ * v₀) := by
  set Δ := u₀ * v₁ - u₁ * v₀ with hΔdef
  set X := (u₀ * w₁ - u₁ * w₀) * Δ with hX
  set Y := (w₀ * v₁ - w₁ * v₀) * Δ with hY
  by_contra hneg
  push Not at hneg
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have hq : 0 < v₀ ^ 2 + v₁ ^ 2 := by
    rcases lt_or_eq_of_le (by positivity : 0 ≤ v₀ ^ 2 + v₁ ^ 2) with h | h
    · exact h
    · have h₀ : v₀ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
      have h₁ : v₁ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
      exact absurd (by rw [hΔdef, h₀, h₁]; ring) hΔ
  -- w = (Y u + X v)/Δ² の形から，(v・w)Δ² = Y(u・v) + X|v|²
  have key : (v₀ * w₀ + v₁ * w₁) * Δ ^ 2 = Y * (u₀ * v₀ + u₁ * v₁) + X * (v₀ ^ 2 + v₁ ^ 2) := by
    rw [hX, hY, hΔdef]; ring
  have hYm : -X * (v₀ ^ 2 + v₁ ^ 2) ≤ Y * (u₀ * v₀ + u₁ * v₁) := by
    nlinarith [mul_nonneg hvw hΔ2.le]
  have hXq : 0 < -X * (v₀ ^ 2 + v₁ ^ 2) := mul_pos (by linarith) hq
  have heq' : X ^ 2 * (v₀ ^ 2 + v₁ ^ 2) = Y ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by
    rw [hX, hY]; linear_combination Δ ^ 2 * heq
  -- Lagrange の恒等式 |u|²|v|² = (u・v)² + Δ²
  have hL : (u₀ ^ 2 + u₁ ^ 2) * (v₀ ^ 2 + v₁ ^ 2) = (u₀ * v₀ + u₁ * v₁) ^ 2 + Δ ^ 2 := by
    rw [hΔdef]; ring
  have hsq : (-X * (v₀ ^ 2 + v₁ ^ 2)) ^ 2 ≤ (Y * (u₀ * v₀ + u₁ * v₁)) ^ 2 :=
    pow_le_pow_left₀ hXq.le hYm 2
  have hY0 : Y ^ 2 * Δ ^ 2 ≤ 0 := by
    have : (-X * (v₀ ^ 2 + v₁ ^ 2)) ^ 2 = Y ^ 2 * ((u₀ * v₀ + u₁ * v₁) ^ 2 + Δ ^ 2) := by
      rw [← hL]; linear_combination (v₀ ^ 2 + v₁ ^ 2) * heq'
    nlinarith
  have : Y = 0 := by
    have := le_antisymm hY0 (by positivity)
    rcases mul_eq_zero.1 this with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    · exact absurd h hΔ2.ne'
  rw [this, zero_mul] at hYm
  linarith

open EuclideanGeometry in
/-- 三角形の面積と内接円の半径（S = ½ r(a + b + c)）：三角形 ABC の3辺のそれぞれに，その辺上の点で
接する円（内接円）の半径を r とすると，三角形 ABC の面積は ½ r(AB + BC + CA)。中心 I が三角形の
内側にあり，三角形が IBC，ICA，IAB に分かれ，それぞれの高さが r であることから。 -/
theorem area_triangle_eq_inradius {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (ω : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hAB : ∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set _) ∩ ω = {Q})
    (hBC : ∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set _) ∩ ω = {Q})
    (hCA : ∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set _) ∩ ω = {Q}) :
    (volume (convexHull ℝ {A, B, C})).toReal =
      ω.radius * (dist A B + dist B C + dist C A) / 2 := by
  obtain ⟨hr, hAB₁, hAB₂, hAB₃⟩ := tangent_segment_coords hAB
  obtain ⟨-, hBC₁, -, -⟩ := tangent_segment_coords hBC
  obtain ⟨-, hCA₁, -, hCA₃⟩ := tangent_segment_coords hCA
  have hΔ := cross_ne_zero_of_affineIndependent hABC
  set I := ω.center
  set r := ω.radius
  clear_value I r
  -- 中心と辺の距離は半径：r · XY = |T|（T は XY→ と XI→ の外積）
  have hd {X Y : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
      (h : r ^ 2 * ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) = T ^ 2) : r * dist X Y = |T| := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
      ← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_sq_eq_abs]
    congr 1
    linear_combination h
  -- 三角形 ABC の面積は |Δ|/2（Δ は AB→ と AC→ の外積）
  have hS : (volume (convexHull ℝ {A, B, C})).toReal =
      |(B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)| / 2 := by
    rw [area_triangle_inner, ← Real.sqrt_sq_eq_abs]
    congr 2
    simp [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, sq_abs]
    ring
  rw [hS, mul_add, mul_add, hd hAB₁, hd hBC₁,
    hd (T := (I 0 - A 0) * (C 1 - A 1) - (I 1 - A 1) * (C 0 - A 0)) (by linear_combination hCA₁)]
  -- 内接円の中心は3辺のどれについても頂点の側にある：三角形 ABI，AIC，IBC の符号つき面積（の2倍）
  -- T₁，T₂，T₃ は Δ と同符号
  have h₁ := cross_mul_cross_nonneg hΔ hCA₃ (by
    linear_combination (-((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2)) * hAB₁ +
      ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * hCA₁)
  have h₂ := cross_mul_cross_nonneg (u₀ := C 0 - A 0) (u₁ := C 1 - A 1) (v₀ := B 0 - A 0)
    (v₁ := B 1 - A 1) (w₀ := I 0 - A 0) (w₁ := I 1 - A 1) (fun h ↦ hΔ (by linear_combination -h))
    hAB₂ (by linear_combination ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * hAB₁ -
      ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * hCA₁)
  have h₃ := cross_mul_cross_nonneg (u₀ := C 0 - B 0) (u₁ := C 1 - B 1) (v₀ := A 0 - B 0)
    (v₁ := A 1 - B 1) (w₀ := I 0 - B 0) (w₁ := I 1 - B 1) (fun h ↦ hΔ (by linear_combination h))
    hAB₃ (by linear_combination ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) * hAB₁ -
      ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * hBC₁)
  rw [show ((C 0 - A 0) * (I 1 - A 1) - (C 1 - A 1) * (I 0 - A 0)) *
      ((C 0 - A 0) * (B 1 - A 1) - (C 1 - A 1) * (B 0 - A 0)) =
      ((I 0 - A 0) * (C 1 - A 1) - (I 1 - A 1) * (C 0 - A 0)) *
      ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) by ring] at h₂
  rw [show (C 0 - B 0) * (A 1 - B 1) - (C 1 - B 1) * (A 0 - B 0) =
      (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) by ring] at h₃
  -- Δ = T₁ + T₂ + T₃
  have hsum : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) =
      ((B 0 - A 0) * (I 1 - A 1) - (B 1 - A 1) * (I 0 - A 0)) +
      ((I 0 - A 0) * (C 1 - A 1) - (I 1 - A 1) * (C 0 - A 0)) +
      ((C 0 - B 0) * (I 1 - B 1) - (C 1 - B 1) * (I 0 - B 0)) := by ring
  generalize (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) = Δ at hΔ h₁ h₂ h₃ hsum ⊢
  generalize (B 0 - A 0) * (I 1 - A 1) - (B 1 - A 1) * (I 0 - A 0) = T₁ at h₁ hsum ⊢
  generalize (I 0 - A 0) * (C 1 - A 1) - (I 1 - A 1) * (C 0 - A 0) = T₂ at h₂ hsum ⊢
  generalize (C 0 - B 0) * (I 1 - B 1) - (C 1 - B 1) * (I 0 - B 0) = T₃ at h₃ hsum ⊢
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · rw [abs_of_neg hneg, abs_of_nonpos (nonpos_of_mul_nonneg_left h₁ hneg),
      abs_of_nonpos (nonpos_of_mul_nonneg_left h₂ hneg),
      abs_of_nonpos (nonpos_of_mul_nonneg_left h₃ hneg)]
    linarith
  · rw [abs_of_pos hpos, abs_of_nonneg ((mul_nonneg_iff_of_pos_right hpos).1 h₁),
      abs_of_nonneg ((mul_nonneg_iff_of_pos_right hpos).1 h₂),
      abs_of_nonneg ((mul_nonneg_iff_of_pos_right hpos).1 h₃)]
    linarith

open EuclideanGeometry in
/-- 内接円の半径（r = 2S/(a + b + c)）：三角形 ABC の3辺のそれぞれに，その辺上の点で接する円
（内接円）の半径は 2S/(AB + BC + CA)（S は三角形 ABC の面積）。`area_triangle_eq_inradius` を
半径について解いた形。 -/
theorem inradius_eq_area {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (ω : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hAB : ∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set _) ∩ ω = {Q})
    (hBC : ∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set _) ∩ ω = {Q})
    (hCA : ∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set _) ∩ ω = {Q}) :
    ω.radius = 2 * (volume (convexHull ℝ {A, B, C})).toReal / (dist A B + dist B C + dist C A) := by
  have hAB' : A ≠ B := fun h ↦ (hABC.injective.ne (show (0 : Fin 3) ≠ 1 by decide)) (by simpa)
  have hp : 0 < dist A B + dist B C + dist C A := by
    have := dist_pos.2 hAB'
    positivity
  rw [area_triangle_eq_inradius hABC ω hAB hBC hCA]
  field_simp

/-- 三角形の内接円の存在：一直線上にない3点 A, B, C を頂点とする三角形には，3辺 AB, BC, CA のそれぞれに，
その辺上の点で接する円（辺を含む直線との共有点がただ1つで，それが辺上にある）がある。空間の三角形では，
この条件を満たす球面になる。 -/
theorem exists_incircle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A B C : E}
    (h : AffineIndependent ℝ ![A, B, C]) :
    ∃ ω : EuclideanGeometry.Sphere E,
      (∃ Q ∈ segment ℝ A B, (line[ℝ, A, B] : Set E) ∩ ω = {Q}) ∧
        (∃ Q ∈ segment ℝ B C, (line[ℝ, B, C] : Set E) ∩ ω = {Q}) ∧
        ∃ Q ∈ segment ℝ C A, (line[ℝ, C, A] : Set E) ∩ ω = {Q} := by
  let T : Affine.Triangle ℝ E := ⟨![A, B, C], h⟩
  have key {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ∃ Q ∈ segment ℝ (T.points i) (T.points j),
        (line[ℝ, T.points i, T.points j] : Set E) ∩ T.insphere = {Q} := by
    refine ⟨T.touchpoint ∅ k,
      mem_segment_iff_wbtw.2 (T.sbtw_touchpoint_empty hik hij hjk.symm).wbtw, ?_⟩
    rw [inter_sphere_eq_singleton_iff]
    have hs : ({k}ᶜ : Set (Fin 3)) = {i, j} := by grind
    simpa [Affine.Simplex.range_faceOpposite_points, hs, Set.image_insert_eq] using
      T.isTangentAt_insphere_touchpoint k
  exact ⟨T.insphere, key (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    key (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
    key (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)⟩

/-! ### 正弦定理 -/

open EuclideanGeometry in
/-- 正弦定理 a = 2R sin A：三角形 ABC の外接円の中心を O，半径を r とすると AC = 2r sin∠ABC。外接円は，中心 O が
平面 ABC 上にあって OA = OB = OC = r となることで与える。 -/
theorem dist_eq_two_mul_mul_sin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C O : E} {r : ℝ} (hABC : AffineIndependent ℝ ![A, B, C])
    (hO : O ∈ affineSpan ℝ {A, B, C}) (hA : dist A O = r) (hB : dist B O = r)
    (hC : dist C O = r) : dist A C = 2 * r * Real.sin (∠ A B C) := by
  let T : Affine.Triangle ℝ E := ⟨![A, B, C], hABC⟩
  have hr : r = T.circumradius := by
    refine T.eq_circumradius_of_dist_eq (p := O) ?_ fun i ↦ ?_
    · simpa only [T, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union] using hO
    · fin_cases i <;> assumption
  have hs : dist A C / Real.sin (∠ A B C) = 2 * T.circumradius :=
    T.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
  -- A，B，C は一直線上にないので sin∠ABC ≠ 0。
  have hsin : 0 < Real.sin (∠ A B C) :=
    sin_pos_of_not_collinear (affineIndependent_iff_not_collinear_set.1 hABC)
  rw [hr, ← hs, div_mul_cancel₀ _ hsin.ne']

open EuclideanGeometry in
/-- 正弦定理 a = 2R sin A（座標平面）：座標平面の三角形 ABC の3頂点を通る円の中心を O，半径を r とすると
AC = 2r sin∠ABC。`dist_eq_two_mul_mul_sin` で E が座標平面の場合（平面 ABC は座標平面全体）。 -/
theorem dist_eq_two_mul_mul_sin_fin_two {A B C O : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hA : dist A O = r) (hB : dist B O = r)
    (hC : dist C O = r) : dist A C = 2 * r * Real.sin (∠ A B C) := by
  refine dist_eq_two_mul_mul_sin hABC ?_ hA hB hC
  have h := hABC.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
  simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at h
  rw [h]
  trivial

/-! ### 三角形の成立条件 -/

section TriangleInequality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 三角形の成立条件（⇒）：一直線上にない3点 A, B, C について，3辺の長さは三角不等式を等号なしで
みたす：BC < CA + AB，CA < AB + BC，AB < BC + CA。Mathlib の `dist_lt_dist_add_dist_iff`
（等号が成り立つのは3点が一直線上にあるときだけ）から。 -/
theorem dist_lt_add_of_affineIndependent {A B C : E} (h : AffineIndependent ℝ ![A, B, C]) :
    dist B C < dist C A + dist A B ∧ dist C A < dist A B + dist B C ∧
      dist A B < dist B C + dist C A := by
  rw [affineIndependent_iff_not_collinear_set] at h
  -- P, Q, R が A, B, C の並べ替えなら PR < PQ + QR。
  have key {P Q R : E} (hs : ({P, Q, R} : Set E) = {A, B, C}) : dist P R < dist P Q + dist Q R :=
    dist_lt_dist_add_dist_iff.2 fun hw ↦ h (hs ▸ hw.collinear)
  have h₁ := key (P := B) (Q := A) (R := C) (Set.insert_comm B A {C})
  have h₂ := key (P := C) (Q := B) (R := A) (by
    rw [Set.insert_comm C B, Set.pair_comm C A, Set.insert_comm B A])
  have h₃ := key (P := A) (Q := C) (R := B) (by rw [Set.pair_comm C B])
  rw [dist_comm B A, dist_comm A C] at h₁
  rw [dist_comm C B, dist_comm B A] at h₂
  rw [dist_comm A C, dist_comm C B] at h₃
  exact ⟨by linarith, by linarith, by linarith⟩

open RealInnerProductSpace in
/-- 三角形の成立条件（⇐）：2 次元以上の内積空間で，x < y + z，y < z + x，z < x + y なら，3辺の長さが
x, y, z の三角形がある（一直線上にない3点 A, B, C で BC = x，CA = y，AB = z となるものがある）。
直交する単位ベクトル u, v で C = 0，B = xu，A = pu + qv（p = (x² + y² - z²)/(2x)，
q = √(y² - p²)）とおく（余弦定理で A の位置を決める）。 -/
theorem exists_triangle_of_lt_add (hE : 2 ≤ Module.finrank ℝ E) {x y z : ℝ} (hx : x < y + z)
    (hy : y < z + x) (hz : z < x + y) :
    ∃ A B C : E, AffineIndependent ℝ ![A, B, C] ∧ dist B C = x ∧ dist C A = y ∧ dist A B = z := by
  -- 三角不等式から x, y, z > 0。
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  -- 直交する単位ベクトル u, v。
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  set b := stdOrthonormalBasis ℝ E
  set u := b ⟨0, by omega⟩
  set v := b ⟨1, by omega⟩
  have hu : ‖u‖ = 1 := b.orthonormal.1 _
  have hv : ‖v‖ = 1 := b.orthonormal.1 _
  have huv : ⟪u, v⟫ = 0 := b.orthonormal.2 (by simp [Fin.ext_iff])
  -- y² - p² = (y + z - x)(z + x - y)(x + y - z)(x + y + z)/(4x²) > 0。
  set p := (x ^ 2 + y ^ 2 - z ^ 2) / (2 * x)
  have hq2 : 0 < y ^ 2 - p ^ 2 := by
    have : y ^ 2 - p ^ 2 =
        (y + z - x) * (z + x - y) * (x + y - z) * (x + y + z) / (4 * x ^ 2) := by
      simp only [p]
      field_simp
      ring
    rw [this]
    have := sub_pos.2 hx
    have := sub_pos.2 hy
    have := sub_pos.2 hz
    positivity
  set q := √(y ^ 2 - p ^ 2)
  have hq : 0 < q := Real.sqrt_pos.2 hq2
  have hqq : q ^ 2 = y ^ 2 - p ^ 2 := Real.sq_sqrt hq2.le
  refine ⟨p • u + q • v, x • u, 0, ?_, ?_, ?_, ?_⟩
  · -- A = r₁w，B = r₂w と書けたとすると，v との内積から q = 0 になり矛盾。
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := (0 : E)) (by simp)]
    rintro ⟨w, hw⟩
    obtain ⟨r₁, e₁⟩ := hw (p • u + q • v) (by simp)
    obtain ⟨r₂, e₂⟩ := hw (x • u) (by simp)
    rw [vadd_eq_add, add_zero] at e₁ e₂
    have i₁ := congrArg (⟪·, v⟫) e₁
    have i₂ := congrArg (⟪·, v⟫) e₂
    have i₃ := congrArg (⟪·, u⟫) e₂
    simp only [inner_add_left, real_inner_smul_left, huv, real_inner_self_eq_norm_sq, hu, hv]
      at i₁ i₂ i₃
    have hr₂ : r₂ ≠ 0 := by
      rintro rfl
      simp at i₃
      linarith
    have hwv : ⟪w, v⟫ = 0 := by
      have := i₂.symm
      simp only [mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hr₂
    simp only [hwv, one_pow, mul_one, mul_zero, zero_add] at i₁
    linarith
  · rw [dist_zero_right, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hx0, mul_one]
  · rw [dist_zero_left, ← sq_eq_sq₀ (norm_nonneg _) hy0.le,
      norm_smul_add_smul_sq_of_orthonormal hu hv huv, hqq]
    ring
  · rw [dist_eq_norm, show p • u + q • v - x • u = (p - x) • u + q • v by
        rw [sub_smul]; abel,
      ← sq_eq_sq₀ (norm_nonneg _) hz0.le, norm_smul_add_smul_sq_of_orthonormal hu hv huv, hqq]
    simp only [p]
    field_simp
    ring

/-- 三角形の成立条件：2 次元以上の内積空間で，3辺の長さが x, y, z の三角形がある（一直線上にない
3点 A, B, C で BC = x，CA = y，AB = z となるものがある）ことと，x < y + z，y < z + x，z < x + y は
同値。⇒ は `dist_lt_add_of_affineIndependent`，⇐ は `exists_triangle_of_lt_add`。 -/
theorem exists_triangle_iff (hE : 2 ≤ Module.finrank ℝ E) {x y z : ℝ} :
    (∃ A B C : E, AffineIndependent ℝ ![A, B, C] ∧ dist B C = x ∧ dist C A = y ∧ dist A B = z) ↔
      x < y + z ∧ y < z + x ∧ z < x + y := by
  constructor
  · rintro ⟨A, B, C, h, rfl, rfl, rfl⟩
    exact dist_lt_add_of_affineIndependent h
  · rintro ⟨hx, hy, hz⟩
    exact exists_triangle_of_lt_add hE hx hy hz

open RealInnerProductSpace EuclideanGeometry in
/-- 2辺の長さとその間の角を与えた三角形の存在：2 次元以上の内積空間で，b, c > 0，0 ≤ θ ≤ π なら，
AB = c，AC = b，∠BAC = θ となる3点 A, B, C がある。直交する単位ベクトル u, v で A = 0，B = cu，
C = b(cos θ u + sin θ v) とおく。 -/
theorem exists_dist_dist_angle (hE : 2 ≤ Module.finrank ℝ E) {b c θ : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    ∃ A B C : E, dist A B = c ∧ dist A C = b ∧ ∠ B A C = θ := by
  -- 直交する単位ベクトル u, v。
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  set e := stdOrthonormalBasis ℝ E
  set u := e ⟨0, by omega⟩
  set v := e ⟨1, by omega⟩
  have hu : ‖u‖ = 1 := e.orthonormal.1 _
  have hv : ‖v‖ = 1 := e.orthonormal.1 _
  have huv : ⟪u, v⟫ = 0 := e.orthonormal.2 (by simp [Fin.ext_iff])
  -- w = cos θ u + sin θ v は u となす角が θ の単位ベクトル。
  set w := Real.cos θ • u + Real.sin θ • v
  have hw : ‖w‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by
    rw [norm_smul_add_smul_sq_of_orthonormal hu hv huv, one_pow, Real.cos_sq_add_sin_sq])
  refine ⟨0, c • u, b • w, ?_, ?_, ?_⟩
  · rw [dist_zero_left, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hc, mul_one]
  · rw [dist_zero_left, norm_smul, hw, Real.norm_eq_abs, abs_of_pos hb, mul_one]
  · rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
      InnerProductGeometry.angle_smul_left_of_pos _ _ hc,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hb, InnerProductGeometry.angle, hu, hw,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, huv]
    simp [Real.arccos_cos hθ.1 hθ.2]

end TriangleInequality

/-- 三角形の成立条件：座標平面上に3辺の長さが x, y, z の三角形がある（一直線上にない3点 A, B, C で
BC = x，CA = y，AB = z となるものがある）ことと，x < y + z，y < z + x，z < x + y は同値。
`exists_triangle_iff` で平面の場合。 -/
theorem exists_triangle_iff_fin_two {x y z : ℝ} :
    (∃ A B C : EuclideanSpace ℝ (Fin 2),
        AffineIndependent ℝ ![A, B, C] ∧ dist B C = x ∧ dist C A = y ∧ dist A B = z) ↔
      x < y + z ∧ y < z + x ∧ z < x + y :=
  exists_triangle_iff (by simp)

end NyushiMath
