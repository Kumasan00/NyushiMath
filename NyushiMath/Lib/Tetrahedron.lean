module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector
import NyushiMath.Lib.Volume

/-!
# 四面体の体積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 四面体の体積公式 V = (1/6)|det(AB→, AC→, AD→)|（行列式はスカラー三重積 (AB→ × AC→)·AD→）。
  原点 O と 3点 P, Q, R の形で示し，一般の4点 A, B, C, D は平行移動で
  AB→ = P, AC→ = Q, AD→ = R の場合に帰着する。
- 四面体の体積 = 底面積 × 高さ ÷ 3。底面 △ABC の面積を (1/2)√(|AB→|²|AC→|² - (AB→ · AC→)²)，
  高さを D と平面 ABC の距離 `Metric.infDist` で書く。
  底面が平面 H 上の3点 X, Y, Z の形では，底面積を `μHE[2]`（2 次元のユークリッド Hausdorff 測度），
  高さを頂点と平面 H の距離で書く（3点が一直線上にあっても成り立つ）。高さが共通な四面体の体積比は
  底面積の比。
- 四面体の体積と内接球の半径 V = (1/3)r(S₁ + S₂ + S₃ + S₄)。四面体の内部または面上の点と4つの面で，
  四面体が4つの四面体に分けられること（体積の和）から導く。内接球は，中心と4つの面を含む平面との
  距離がすべて r であることで書く。Mathlib の `Affine.Simplex.volume_eq_inradius_mul` は中心・半径を
  `incenter`・`inradius` で書いているので，それらを使わない形で示す。
- 向かい合う2辺 AD, BC と共通垂線 EF による体積公式 (1/6) AD · BC · EF sin θ（θ は2辺のなす角。
  AD · BC sin θ は √(|AD→|²|BC→|² - (AD→·BC→)²) と書く）。
- 座標空間を `ℝ × ℝ × ℝ` で表す問題のための体積公式 (1/6)|det(AB→, AC→, AD→)|。平面
  x/a + y/b + z/c = 1 と3つの座標平面で囲まれた四面体の体積は abc/6。

座標空間は（`ℝ × ℝ × ℝ` の形を除き）`EuclideanSpace ℝ (Fin 3)`，四面体は4頂点の凸包 `convexHull`，
体積は `volume` で表す。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Pointwise RealInnerProductSpace

/-- 基準四面体：原点と3点 (1, 0, 0), (0, 1, 0), (0, 0, 1) を頂点とする四面体は
x ≥ 0, y ≥ 0, z ≥ 0, x + y + z ≤ 1 の部分。四面体の周と内部
（`mem_convexHull_tetrahedron_zero_iff`）で P, Q, R が基本ベクトルの場合。 -/
private theorem convexHull_unit_tetrahedron :
    convexHull ℝ {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1} =
      {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1} := by
  ext p
  rw [mem_convexHull_tetrahedron_zero_iff]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, h, rfl⟩
    simpa using ⟨ha, hb, hc, h⟩
  -- p = p₀(1, 0, 0) + p₁(0, 1, 0) + p₂(0, 0, 1)。
  · rintro ⟨h₀, h₁, h₂, h⟩
    refine ⟨p 0, p 1, p 2, h₀, h₁, h₂, h, ?_⟩
    ext i
    fin_cases i <;> simp

/-- 基準四面体の体積は 1/6：平面 x = t による断面は直角をはさむ2辺が 1 - t の直角二等辺三角形で，
その面積 (1 - t)²/2 を 0 から 1 まで積分する。 -/
private theorem volume_unit_tetrahedron :
    (volume (convexHull ℝ ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1} : Set (EuclideanSpace ℝ (Fin 3))))).toReal = 1 / 6 := by
  set S : Set (ℝ × ℝ × ℝ) :=
    {q | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.1 + q.2.1 + q.2.2 ≤ 1} with hSdef
  have hpre : (fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹'
      convexHull ℝ {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1} = S := by
    rw [convexHull_unit_tetrahedron]
    rfl
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd.fst).inter
        ((measurableSet_le measurable_const measurable_snd.snd).inter
          (measurableSet_le ((measurable_fst.add measurable_snd.fst).add measurable_snd.snd)
            measurable_const)))
  have hSb : Bornology.IsBounded S := by
    refine (Metric.isBounded_Icc (0 : ℝ × ℝ × ℝ) 1).subset fun q ⟨h₀, h₁, h₂, h⟩ ↦ ?_
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    refine ⟨⟨h₀, h₁, h₂⟩, ?_, ?_, ?_⟩ <;> linarith
  -- 0 ≤ t ≤ 1 での断面の面積は (1 - t)²/2。
  have hslice : ∀ t ∈ uIcc (0 : ℝ) 1,
      (volume {w : ℝ × ℝ | (t, w) ∈ S}).toReal = (t - 1) ^ 2 / 2 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hset : {w : ℝ × ℝ | (t, w) ∈ S} =
        {w : ℝ × ℝ | w.1 ∈ Icc 0 (1 - t) ∧ w.2 ∈ Icc ((fun _ ↦ (0 : ℝ)) w.1) (1 - t - w.1)} := by
      ext w
      simp only [hSdef, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨-, h₁, h₂, h⟩
        exact ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩
      · rintro ⟨⟨h₁, -⟩, h₂, h⟩
        exact ⟨ht.1, h₁, h₂, by linarith⟩
    rw [hset, area_between (by linarith [ht.2])
      continuous_const.integrableOn_Icc
      (by fun_prop : Continuous fun y : ℝ ↦ 1 - t - y).integrableOn_Icc
      (fun y hy ↦ show (0 : ℝ) ≤ 1 - t - y by linarith [hy.2])]
    simp only [sub_zero]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [← volume_preimage_toLp_fin_three, hpre,
    volume_eq_integral_slice hS hSb zero_le_one
      fun q hq ↦ ⟨hq.1, by linarith [hq.2.1, hq.2.2.1, hq.2.2.2]⟩,
    intervalIntegral.integral_congr hslice, intervalIntegral.integral_div,
    NyushiMath.integral_sub_right_sq]
  norm_num

/-- 四面体の体積公式：原点 O と 3点 P(x₁, y₁, z₁), Q(x₂, y₂, z₂), R(x₃, y₃, z₃) を頂点とする
四面体の体積は (1/6)|det(OP→, OQ→, OR→)|。`volume_tetrahedron_fin_three` で A = O の場合だが，
証明ではこちらを先に示し，平行移動で `volume_tetrahedron_fin_three` を導く。 -/
theorem volume_tetrahedron_origin_fin_three (P Q R : EuclideanSpace ℝ (Fin 3)) :
    (volume (convexHull ℝ {0, P, Q, R})).toReal =
      |Matrix.det !![P 0, P 1, P 2; Q 0, Q 1, Q 2; R 0, R 1, R 2]| / 6 := by
  -- 基本ベクトルを OP→, OQ→, OR→ に移す線形写像 L で，基準四面体の像になる。
  set L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.smulRight P +
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.smulRight Q +
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.smulRight R with hL
  have hdet : LinearMap.det L = Matrix.det !![P 0, P 1, P 2; Q 0, Q 1, Q 2; R 0, R 1, R 2] := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hL]
    ring
  have h : convexHull ℝ {0, P, Q, R} = L '' convexHull ℝ {0, EuclideanSpace.single 0 1,
      EuclideanSpace.single 1 1, EuclideanSpace.single 2 1} := by
    rw [LinearMap.image_convexHull]
    simp [Set.image_insert_eq, hL]
  rw [h, Measure.addHaar_image_linearMap, ENNReal.toReal_mul, hdet,
    ENNReal.toReal_ofReal (abs_nonneg _), volume_unit_tetrahedron]
  ring

/-- 四面体の体積公式：4点 A, B, C, D を頂点とする四面体の体積は，
AB→ = (x₁, y₁, z₁), AC→ = (x₂, y₂, z₂), AD→ = (x₃, y₃, z₃) として (1/6)|det(AB→, AC→, AD→)|。 -/
theorem volume_tetrahedron_fin_three (A B C D : EuclideanSpace ℝ (Fin 3)) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      |Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2; C 0 - A 0, C 1 - A 1, C 2 - A 2;
        D 0 - A 0, D 1 - A 1, D 2 - A 2]| / 6 := by
  -- A を原点に移す平行移動で，O と AB→, AC→, AD→ の終点を頂点とする四面体に帰着する。
  have h : convexHull ℝ {A, B, C, D} = A +ᵥ convexHull ℝ {0, B - A, C - A, D - A} := by
    rw [← convexHull_vadd]
    simp [Set.vadd_set_insert]
  rw [h, measure_vadd, volume_tetrahedron_origin_fin_three]
  simp

/-- 四面体（三角錐）の体積 = 底面積 × 高さ ÷ 3：4点 A, B, C, D を
頂点とする四面体の体積は，底面 △ABC の面積 S = (1/2)√(|AB→|²|AC→|² - (AB→ · AC→)²) と，
D から平面 ABC までの距離 h を用いて (1/3)Sh。
法線ベクトル n = AB→ × AC→ について，|n| = √(|AB→|²|AC→|² - (AB→ · AC→)²)（ラグランジュの恒等式），
平面 ABC は n · (X - A) = 0 で h = |n · AD→|/|n|（点と平面の距離），n · AD→ = det(AB→, AC→, AD→)
なので，`volume_tetrahedron_fin_three` の (1/6)|det(AB→, AC→, AD→)| に等しい。
A, B, C が一直線上にあってもよい（n = 0 なので，体積も底面積も 0）。 -/
theorem volume_tetrahedron_base_height (A B C D : EuclideanSpace ℝ (Fin 3)) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      1 / 3 * (1 / 2 * √(‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫ ^ 2)) *
        Metric.infDist D (affineSpan ℝ {A, B, C}) := by
  -- 法線ベクトル n = AB→ × AC→。
  set n : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (crossProduct (WithLp.ofLp (B -ᵥ A)) (WithLp.ofLp (C -ᵥ A)))
  have hn₀ : n 0 = (B 1 - A 1) * (C 2 - A 2) - (B 2 - A 2) * (C 1 - A 1) := by
    simp [n, cross_apply]
    ring
  have hn₁ : n 1 = (B 2 - A 2) * (C 0 - A 0) - (B 0 - A 0) * (C 2 - A 2) := by
    simp [n, cross_apply]
    ring
  have hn₂ : n 2 = (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) := by
    simp [n, cross_apply]
    ring
  -- n は AB→, AC→ に垂直。
  have hnB : ⟪n, B -ᵥ A⟫ = 0 := by
    rw [inner_eq_fin_three, hn₀, hn₁, hn₂]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  have hnC : ⟪n, C -ᵥ A⟫ = 0 := by
    rw [inner_eq_fin_three, hn₀, hn₁, hn₂]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  -- n · AD→ = det(AB→, AC→, AD→)。
  have hdet : ⟪n, D -ᵥ A⟫ = Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2;
      C 0 - A 0, C 1 - A 1, C 2 - A 2; D 0 - A 0, D 1 - A 1, D 2 - A 2] := by
    rw [inner_eq_fin_three, hn₀, hn₁, hn₂]
    simp [Matrix.det_fin_three]
    ring
  -- ラグランジュの恒等式 |n|² = |AB→|²|AC→|² - (AB→ · AC→)²。
  have hlag : ‖n‖ ^ 2 = ‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_eq_fin_three, inner_eq_fin_three, inner_eq_fin_three,
      inner_eq_fin_three, hn₀, hn₁, hn₂]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  rw [volume_tetrahedron_fin_three, ← hdet, ← hlag, Real.sqrt_sq (norm_nonneg _)]
  by_cases h : AffineIndependent ℝ ![A, B, C]
  -- A, B, C が一直線上にあるとき，n = 0 で両辺とも 0。
  swap
  · have hn0 : n = 0 := by
      rw [affineIndependent_iff_cross_ne_zero_fin_three, not_not] at h
      exact congrArg (WithLp.toLp 2) h
    simp [hn0]
  -- A, B, C が一直線上にないとき，AB→, AC→ は1次独立で，n ≠ 0。
  have hn0 : n ≠ 0 := fun h0 ↦
    (affineIndependent_iff_cross_ne_zero_fin_three.1 h) (congrArg WithLp.ofLp h0)
  -- 平面 ABC は n · (X - A) = 0，すなわち n · X - n · A = 0。
  have hplane : (affineSpan ℝ {A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) =
      {X | ⟪n, X⟫ + -⟪n, A⟫ = 0} := by
    rw [affineSpan_eq_setOf_inner finrank_euclideanSpace_fin hn0 h hnB hnC]
    ext X
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, inner_sub_right, ← sub_eq_add_neg]
  have hh : ⟪n, D⟫ + -⟪n, A⟫ = ⟪n, D -ᵥ A⟫ := by
    rw [vsub_eq_sub, inner_sub_right, sub_eq_add_neg]
  rw [hplane, NyushiMath.infDist_hyperplane hn0, hh]
  have : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 hn0
  field_simp
  ring

/-- 四面体（三角錐）の体積 = 底面積 × 高さ ÷ 3（底面が平面 H 上にある形）：空間の平面 H
（2 次元のアフィン部分空間）上の3点 X, Y, Z と点 O を頂点とする四面体の体積は，底面 △XYZ の面積 S
（2 次元のユークリッド Hausdorff 測度 `μHE[2]`）と，O と平面 H の距離 h を用いて (1/3)Sh。
錐体の体積 `volume_convexHull_insert_eq_area_mul_infDist` で底面が三角形の場合
（X, Y, Z が一直線上にあってもよい）。 -/
theorem volume_tetrahedron_eq_area_mul_infDist {O X Y Z : EuclideanSpace ℝ (Fin 3)}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hH : Module.finrank ℝ H.direction = 2)
    (hX : X ∈ H) (hY : Y ∈ H) (hZ : Z ∈ H) :
    (volume (convexHull ℝ {O, X, Y, Z})).toReal =
      1 / 3 * (μHE[2] (convexHull ℝ {X, Y, Z})).toReal * Metric.infDist O H := by
  exact volume_convexHull_insert_eq_area_mul_infDist ((Set.toFinite _).isCompact_convexHull ℝ) hH
    (by simp [insert_subset_iff, hX, hY, hZ])

/-- 高さが共通な四面体の体積比は底面積の比：点 O と，同じ平面 H 上にある3点 X, Y, Z および
3点 X', Y', Z' について，四面体 OXYZ と OX'Y'Z' の体積の比は，底面 △XYZ と △X'Y'Z' の面積
（`μHE[2]`）の比に等しい（分母を払った形）。`volume_tetrahedron_eq_area_mul_infDist` による。 -/
theorem volume_tetrahedron_mul_area_eq {O X Y Z X' Y' Z' : EuclideanSpace ℝ (Fin 3)}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hH : Module.finrank ℝ H.direction = 2)
    (hX : X ∈ H) (hY : Y ∈ H) (hZ : Z ∈ H) (hX' : X' ∈ H) (hY' : Y' ∈ H) (hZ' : Z' ∈ H) :
    (volume (convexHull ℝ {O, X, Y, Z})).toReal * (μHE[2] (convexHull ℝ {X', Y', Z'})).toReal =
      (volume (convexHull ℝ {O, X', Y', Z'})).toReal *
        (μHE[2] (convexHull ℝ {X, Y, Z})).toReal := by
  rw [volume_tetrahedron_eq_area_mul_infDist hH hX hY hZ,
    volume_tetrahedron_eq_area_mul_infDist hH hX' hY' hZ']
  ring

/-- 四面体の分割：四面体 ABCD の内部または面上の点 X と4つの面で，四面体は4つの四面体に分けられ，
V(ABCD) = V(ABCX) + V(ACDX) + V(ADBX) + V(BCDX)。AX→ = sAB→ + tAC→ + uAD→ とおくと，右辺の体積は順に
V(ABCD) の u 倍，s 倍，t 倍，1 - s - t - u 倍（`volume_tetrahedron_fin_three` の行列式による）。
A, B, C, D が同一平面上にあってもよい。 -/
theorem volume_tetrahedron_eq_add {A B C D X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ convexHull ℝ {A, B, C, D}) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      (volume (convexHull ℝ {A, B, C, X})).toReal + (volume (convexHull ℝ {A, C, D, X})).toReal +
        (volume (convexHull ℝ {A, D, B, X})).toReal +
        (volume (convexHull ℝ {B, C, D, X})).toReal := by
  obtain ⟨s, t, u, hs, ht, hu, hstu, rfl⟩ := mem_convexHull_tetrahedron_iff.1 hX
  simp only [volume_tetrahedron_fin_three, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have key {d x y z w : ℝ} (hx : x = u * d) (hy : y = s * d) (hz : z = t * d)
      (hw : w = -((1 - s - t - u) * d)) :
      |d| / 6 = |x| / 6 + |y| / 6 + |z| / 6 + |w| / 6 := by
    rw [hx, hy, hz, hw, abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu,
      abs_of_nonneg hs, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ 1 - s - t - u)]
    ring
  refine key ?_ ?_ ?_ ?_ <;> ring

/-- 四面体の体積と内接球の半径（V = (1/3)r(S₁ + S₂ + S₃ + S₄)）：四面体 ABCD の内部または面上の点 I と，
4つの面 ABC，ACD，ADB，BCD を含む平面との距離がすべて r（I は内接球の中心，r は半径）のとき，
四面体 ABCD の体積は (1/3)r(△ABC + △ACD + △ADB + △BCD)。面積は 2 次元のユークリッド
Hausdorff 測度 `μHE[2]` で書く。`volume_tetrahedron_eq_add` で X = I とし，4つの四面体の高さがすべて
r の場合。 -/
theorem volume_tetrahedron_eq_inradius_mul {A B C D I : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (hI : I ∈ convexHull ℝ {A, B, C, D})
    (h₁ : Metric.infDist I (affineSpan ℝ {A, B, C}) = r)
    (h₂ : Metric.infDist I (affineSpan ℝ {A, C, D}) = r)
    (h₃ : Metric.infDist I (affineSpan ℝ {A, D, B}) = r)
    (h₄ : Metric.infDist I (affineSpan ℝ {B, C, D}) = r) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      1 / 3 * r * ((μHE[2] (convexHull ℝ {A, B, C})).toReal +
        (μHE[2] (convexHull ℝ {A, C, D})).toReal + (μHE[2] (convexHull ℝ {A, D, B})).toReal +
        (μHE[2] (convexHull ℝ {B, C, D})).toReal) := by
  simp only [volume_tetrahedron_eq_add hI, volume_tetrahedron_base_height, h₁, h₂, h₃, h₄,
    area_triangle_inner_hausdorff, vsub_eq_sub]
  ring

/-- 向かい合う2辺と共通垂線による四面体の体積：四面体 ABCD の向かい合う2辺を含む直線 AD, BC 上に
それぞれ点 E, F があり，EF が AD, BC の両方と垂直（EF は共通垂線）なら，体積は
(1/6)√(|AD→|²|BC→|² - (AD→·BC→)²)・EF。2辺のなす角を θ とすれば (1/6) AD · BC · EF sin θ。
行列式 det(AB→, AC→, AD→) の2乗は AD→, BC→, EF→ のグラム行列式に等しく，垂直の条件から
(|AD→|²|BC→|² - (AD→·BC→)²)|EF→|² になる。 -/
theorem volume_tetrahedron_common_perpendicular {A B C D E F : EuclideanSpace ℝ (Fin 3)}
    (hE : E ∈ line[ℝ, A, D]) (hF : F ∈ line[ℝ, B, C])
    (hAD : ⟪F - E, D - A⟫ = 0) (hBC : ⟪F - E, C - B⟫ = 0) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      √(‖D - A‖ ^ 2 * ‖C - B‖ ^ 2 - ⟪D - A, C - B⟫ ^ 2) * ‖F - E‖ / 6 := by
  -- AE→ = e AD→，BF→ = f BC→ を成分で書く。
  obtain ⟨e, he⟩ := vadd_left_mem_affineSpan_pair.1
    (show (E - A) +ᵥ A ∈ line[ℝ, A, D] by simpa using hE)
  obtain ⟨f, hf⟩ := vadd_left_mem_affineSpan_pair.1
    (show (F - B) +ᵥ B ∈ line[ℝ, B, C] by simpa using hF)
  have hE' (i : Fin 3) : E i = A i + e * (D i - A i) := by
    have := congrArg (· i) he
    simp at this
    linarith
  have hF' (i : Fin 3) : F i = B i + f * (C i - B i) := by
    have := congrArg (· i) hf
    simp at this
    linarith
  -- EF→ = AB→ + f BC→ - e AD→ なので，行列式は det(EF→, BC→, AD→) に等しい。
  have hrow : Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2;
      C 0 - A 0, C 1 - A 1, C 2 - A 2; D 0 - A 0, D 1 - A 1, D 2 - A 2] =
      Matrix.det !![(F - E) 0, (F - E) 1, (F - E) 2; (C - B) 0, (C - B) 1, (C - B) 2;
        (D - A) 0, (D - A) 1, (D - A) 2] := by
    simp only [Matrix.det_fin_three, PiLp.sub_apply, hE', hF']
    simp
    ring
  -- 行列式の2乗は AD→，BC→，EF→ のグラム行列式。
  have hgram : Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2;
      C 0 - A 0, C 1 - A 1, C 2 - A 2; D 0 - A 0, D 1 - A 1, D 2 - A 2] ^ 2 =
      (‖D - A‖ ^ 2 * ‖C - B‖ ^ 2 - ⟪D - A, C - B⟫ ^ 2) * ‖F - E‖ ^ 2 +
        2 * ⟪D - A, C - B⟫ * ⟪F - E, C - B⟫ * ⟪F - E, D - A⟫ -
        ‖D - A‖ ^ 2 * ⟪F - E, C - B⟫ ^ 2 - ‖C - B‖ ^ 2 * ⟪F - E, D - A⟫ ^ 2 := by
    rw [hrow, Matrix.det_fin_three]
    generalize F - E = u, C - B = v, D - A = w
    simp only [norm_sq_eq_fin_three, inner_eq_fin_three]
    simp
    ring
  have hdet : Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2; C 0 - A 0, C 1 - A 1, C 2 - A 2;
      D 0 - A 0, D 1 - A 1, D 2 - A 2] ^ 2 =
      (‖D - A‖ ^ 2 * ‖C - B‖ ^ 2 - ⟪D - A, C - B⟫ ^ 2) * ‖F - E‖ ^ 2 := by
    rw [hgram, hAD, hBC]
    ring
  rw [volume_tetrahedron_fin_three, ← Real.sqrt_sq_eq_abs, hdet, Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- 四面体の体積公式（座標空間 `ℝ × ℝ × ℝ` の形）：4点 A, B, C, D を頂点とする四面体の体積は
(1/6)|det(AB→, AC→, AD→)|。`volume_tetrahedron_fin_three` を，点を `ℝ × ℝ × ℝ` で表す問題のために
書き直したもの（`volume_convexHull_toLp_fin_three` で移す）。 -/
theorem volume_tetrahedron (A B C D : ℝ × ℝ × ℝ) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      |Matrix.det !![B.1 - A.1, B.2.1 - A.2.1, B.2.2 - A.2.2; C.1 - A.1, C.2.1 - A.2.1,
        C.2.2 - A.2.2; D.1 - A.1, D.2.1 - A.2.1, D.2.2 - A.2.2]| / 6 := by
  rw [volume_convexHull_toLp_fin_three]
  simp only [image_insert_eq, image_singleton]
  rw [volume_tetrahedron_fin_three]
  simp

/-- 座標平面で切り取る四面体：a, b, c > 0 のとき，原点と3点 (a, 0, 0), (0, b, 0), (0, 0, c) を
頂点とする四面体は x ≥ 0, y ≥ 0, z ≥ 0, x/a + y/b + z/c ≤ 1 の部分（平面 x/a + y/b + z/c = 1 と
3つの座標平面で囲まれた部分）。 -/
theorem convexHull_tetrahedron_axes {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    convexHull ℝ {0, (a, 0, 0), (0, b, 0), (0, 0, c)} =
      {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.1 / a + q.2.1 / b + q.2.2 / c ≤ 1} := by
  ext ⟨x, y, z⟩
  rw [mem_convexHull_tetrahedron_zero_iff]
  simp only [mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero,
    zero_add, Prod.mk.injEq]
  constructor
  · rintro ⟨s, t, u, hs, ht, hu, h, rfl, rfl, rfl⟩
    refine ⟨by positivity, by positivity, by positivity, ?_⟩
    rw [mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne',
      mul_div_cancel_right₀ _ hc.ne']
    exact h
  · rintro ⟨hx, hy, hz, h⟩
    exact ⟨x / a, y / b, z / c, by positivity, by positivity, by positivity, h,
      by field_simp, by field_simp, by field_simp⟩

/-- 座標平面で切り取る四面体の体積：a, b, c > 0 のとき，平面 x/a + y/b + z/c = 1 と3つの座標平面で
囲まれた四面体（x ≥ 0, y ≥ 0, z ≥ 0, x/a + y/b + z/c ≤ 1 の部分）の体積は abc/6。
`volume_tetrahedron` で4頂点が原点と (a, 0, 0), (0, b, 0), (0, 0, c) の場合
（`convexHull_tetrahedron_axes`）。 -/
theorem volume_tetrahedron_axes {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (volume {q : ℝ × ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
      q.1 / a + q.2.1 / b + q.2.2 / c ≤ 1}).toReal = a * b * c / 6 := by
  rw [← convexHull_tetrahedron_axes ha hb hc, volume_tetrahedron, Matrix.det_fin_three]
  simp [abs_of_pos (mul_pos (mul_pos ha hb) hc)]

end NyushiMath
