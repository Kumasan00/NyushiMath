module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Volume

/-!
# 四面体の体積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 四面体の体積公式 V = (1/6)|det(AB→, AC→, AD→)|（行列式はスカラー三重積 (AB→ × AC→)·AD→）。
  原点 O と 3点 P, Q, R の形で示し，一般の4点 A, B, C, D は平行移動で
  AB→ = P, AC→ = Q, AD→ = R の場合に帰着する。
- 四面体の体積 = 底面積 × 高さ ÷ 3。底面 △ABC の面積を (1/2)√(|AB→|²|AC→|² - (AB→ · AC→)²)，
  高さを D と平面 ABC の距離 `Metric.infDist` で書く。
  座標空間は `EuclideanSpace ℝ (Fin 3)`，四面体は4頂点の凸包 `convexHull`，体積は `volume` で表す。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Pointwise RealInnerProductSpace

/-- 基準四面体：原点と3点 (1, 0, 0), (0, 1, 0), (0, 0, 1) を頂点とする四面体は
x ≥ 0, y ≥ 0, z ≥ 0, x + y + z ≤ 1 の部分。四面体の周と内部
（`mem_convexHull_tetrahedron_zero_iff`）で P, Q, R が基本ベクトルの場合。 -/
theorem convexHull_unit_tetrahedron :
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
theorem volume_unit_tetrahedron :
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
    rw [hset, area_between measurable_const (by fun_prop) (by linarith [ht.2])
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
四面体の体積は (1/6)|det(OP→, OQ→, OR→)|。`volume_tetrahedron` で A = O の場合だが，
証明ではこちらを先に示し，平行移動で `volume_tetrahedron` を導く。 -/
theorem volume_tetrahedron_origin (P Q R : EuclideanSpace ℝ (Fin 3)) :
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
theorem volume_tetrahedron (A B C D : EuclideanSpace ℝ (Fin 3)) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      |Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2; C 0 - A 0, C 1 - A 1, C 2 - A 2;
        D 0 - A 0, D 1 - A 1, D 2 - A 2]| / 6 := by
  -- A を原点に移す平行移動で，O と AB→, AC→, AD→ の終点を頂点とする四面体に帰着する。
  have h : convexHull ℝ {A, B, C, D} = A +ᵥ convexHull ℝ {0, B - A, C - A, D - A} := by
    rw [← convexHull_vadd]
    simp [Set.vadd_set_insert]
  rw [h, measure_vadd, volume_tetrahedron_origin]
  simp

/-- 四面体（三角錐）の体積 = 底面積 × 高さ ÷ 3：4点 A, B, C, D（A, B, C は一直線上にない）を
頂点とする四面体の体積は，底面 △ABC の面積 S = (1/2)√(|AB→|²|AC→|² - (AB→ · AC→)²) と，
D から平面 ABC までの距離 h を用いて (1/3)Sh。
法線ベクトル n = AB→ × AC→ について，|n| = √(|AB→|²|AC→|² - (AB→ · AC→)²)（ラグランジュの恒等式），
平面 ABC は n · (X - A) = 0 で h = |n · AD→|/|n|（点と平面の距離），n · AD→ = det(AB→, AC→, AD→)
なので，`volume_tetrahedron` の (1/6)|det(AB→, AC→, AD→)| に等しい。 -/
theorem volume_tetrahedron_base_height (A B C D : EuclideanSpace ℝ (Fin 3))
    (h : AffineIndependent ℝ ![A, B, C]) :
    (volume (convexHull ℝ {A, B, C, D})).toReal =
      1 / 3 * (1 / 2 * √(‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫ ^ 2)) *
        Metric.infDist D (affineSpan ℝ {A, B, C}) := by
  -- 法線ベクトル n = AB→ × AC→。
  set n : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (crossProduct (WithLp.ofLp (B -ᵥ A)) (WithLp.ofLp (C -ᵥ A)))
  -- A, B, C が一直線上にないので AB→, AC→ は1次独立で，n ≠ 0。
  have hn0 : n ≠ 0 := by
    have hli : LinearIndependent ℝ ![B -ᵥ A, C -ᵥ A] := by
      have := (affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0).1 h
      convert this.comp (fun j : Fin 2 ↦ (⟨j.succ, Fin.succ_ne_zero j⟩ : {x : Fin 3 // x ≠ 0}))
        (fun i j hij ↦ Fin.succ_injective _ (congrArg Subtype.val hij)) using 1
      ext j : 1
      fin_cases j <;> rfl
    have hli' : LinearIndependent ℝ ![WithLp.ofLp (B -ᵥ A), WithLp.ofLp (C -ᵥ A)] := by
      convert hli.map' (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap (LinearEquiv.ker _)
        using 1
      ext j : 1
      fin_cases j <;> rfl
    intro h0
    exact crossProduct_ne_zero_iff_linearIndependent.2 hli' (congrArg WithLp.ofLp h0)
  have hinner (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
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
    rw [hinner, hn₀, hn₁, hn₂]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  have hnC : ⟪n, C -ᵥ A⟫ = 0 := by
    rw [hinner, hn₀, hn₁, hn₂]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  -- n · AD→ = det(AB→, AC→, AD→)。
  have hdet : ⟪n, D -ᵥ A⟫ = Matrix.det !![B 0 - A 0, B 1 - A 1, B 2 - A 2;
      C 0 - A 0, C 1 - A 1, C 2 - A 2; D 0 - A 0, D 1 - A 1, D 2 - A 2] := by
    rw [hinner, hn₀, hn₁, hn₂]
    simp [Matrix.det_fin_three]
    ring
  -- ラグランジュの恒等式 |n|² = |AB→|²|AC→|² - (AB→ · AC→)²。
  have hlag : ‖n‖ ^ 2 = ‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - ⟪B -ᵥ A, C -ᵥ A⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hinner, hinner, hinner, hinner, hn₀, hn₁, hn₂]
    simp only [vsub_eq_sub, PiLp.sub_apply]
    ring
  -- 平面 ABC は n · X - n · A = 0：平面 n · (X - A) = 0 に含まれ，どちらも2次元。
  have hplane : (affineSpan ℝ {A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) =
      {X | ⟪n, X⟫ + -⟪n, A⟫ = 0} := by
    set T := AffineSubspace.mk' A (LinearMap.ker (innerₛₗ ℝ n))
    have hle : affineSpan ℝ {A, B, C} ≤ T := by
      rw [affineSpan_le]
      rintro X (rfl | rfl | rfl) <;>
        simp only [SetLike.mem_coe, T, AffineSubspace.mem_mk', LinearMap.mem_ker,
          innerₛₗ_apply_apply, vsub_self, inner_zero_right, hnB, hnC]
    have hfin₁ : Module.finrank ℝ (affineSpan ℝ {A, B, C}).direction = 2 := by
      rw [direction_affineSpan]
      have hr : Set.range ![A, B, C] = {A, B, C} := by
        rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
      have := h.finrank_vectorSpan (n := 2) (by simp)
      rwa [hr] at this
    have hfin₂ : Module.finrank ℝ T.direction = 2 := by
      rw [AffineSubspace.direction_mk']
      have hsurj : Function.Surjective (innerₛₗ ℝ n) := fun r ↦
        ⟨(r / ‖n‖ ^ 2) • n, by
          rw [innerₛₗ_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ (by positivity)]⟩
      have := LinearMap.finrank_range_add_finrank_ker (innerₛₗ ℝ n)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
        finrank_euclideanSpace_fin] at this
      omega
    have heq : affineSpan ℝ {A, B, C} = T :=
      AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
        (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
          (hfin₁.trans hfin₂.symm))
        ⟨A, subset_affineSpan ℝ _ (by simp)⟩ hle
    rw [heq]
    ext X
    simp only [SetLike.mem_coe, T, AffineSubspace.mem_mk', LinearMap.mem_ker, innerₛₗ_apply_apply,
      vsub_eq_sub, inner_sub_right, Set.mem_ofPred_eq, ← sub_eq_add_neg]
  have hh : ⟪n, D⟫ + -⟪n, A⟫ = ⟪n, D -ᵥ A⟫ := by
    rw [vsub_eq_sub, inner_sub_right, sub_eq_add_neg]
  rw [hplane, NyushiMath.infDist_hyperplane hn0, hh, hdet, ← hlag,
    Real.sqrt_sq (norm_nonneg _), volume_tetrahedron]
  have : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 hn0
  field_simp
  ring

end NyushiMath
