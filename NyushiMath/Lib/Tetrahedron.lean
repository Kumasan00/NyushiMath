module

public import Mathlib
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Volume

/-!
# 四面体の体積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 四面体の体積公式 V = (1/6)|det(AB→, AC→, AD→)|（行列式はスカラー三重積 (AB→ × AC→)·AD→）。
  原点 O と 3点 P, Q, R の形で示し，一般の4点 A, B, C, D は平行移動で
  AB→ = P, AC→ = Q, AD→ = R の場合に帰着する。
  座標空間は `EuclideanSpace ℝ (Fin 3)`，四面体は4頂点の凸包 `convexHull`，体積は `volume` で表す。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Pointwise

/-- 座標空間の点 (x, y, z) を `ℝ × ℝ × ℝ` の元 (x, (y, z)) と同一視しても体積は変わらない。 -/
theorem volume_preimage_toLp_fin_three (S : Set (EuclideanSpace ℝ (Fin 3))) :
    volume ((fun q : ℝ × ℝ × ℝ ↦ (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3))) ⁻¹' S) =
      volume S := by
  let e : ℝ × ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow.symm).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.trans
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
  have he : MeasurePreserving e := by
    refine ((PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm)).comp ?_
    exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm
  have hfun : (e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) = fun q ↦ !₂[q.1, q.2.1, q.2.2] := by
    funext q
    ext i
    fin_cases i <;> rfl
  rw [← hfun]
  exact he.measure_preimage_equiv S

/-- 基準四面体：原点と3点 (1, 0, 0), (0, 1, 0), (0, 0, 1) を頂点とする四面体は
x ≥ 0, y ≥ 0, z ≥ 0, x + y + z ≤ 1 の部分。 -/
theorem convexHull_unit_tetrahedron :
    convexHull ℝ {0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
      EuclideanSpace.single 2 1} =
      {p : EuclideanSpace ℝ (Fin 3) | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1} := by
  apply Subset.antisymm
  -- 右辺は4頂点を含む凸集合。
  · refine convexHull_min ?_
      fun p ⟨hp₀, hp₁, hp₂, hp⟩ q ⟨hq₀, hq₁, hq₂, hq⟩ a b ha hb hab ↦ ?_
    · rintro p (rfl | rfl | rfl | rfl) <;> simp
    · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [mul_nonneg ha hp₀, mul_nonneg hb hq₀, mul_nonneg ha hp₁, mul_nonneg hb hq₁,
          mul_nonneg ha hp₂, mul_nonneg hb hq₂, mul_le_mul_of_nonneg_left hp ha,
          mul_le_mul_of_nonneg_left hq hb]
  -- p = (1 - x - y - z)O + x(1, 0, 0) + y(0, 1, 0) + z(0, 0, 1) と4頂点の凸結合で書ける。
  · rintro p ⟨h₀, h₁, h₂, h⟩
    have := (convex_convexHull ℝ ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
        EuclideanSpace.single 2 1} : Set (EuclideanSpace ℝ (Fin 3)))).sum_mem (t := Finset.univ)
      (w := ![1 - p 0 - p 1 - p 2, p 0, p 1, p 2])
      (z := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1])
      (fun i _ ↦ by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
    have hp : (∑ i, ![1 - p 0 - p 1 - p 2, p 0, p 1, p 2] i •
        ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1] i :
          EuclideanSpace ℝ (Fin 3)) = p := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_four]
    exact hp ▸ this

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
四面体の体積は (1/6)|det(OP→, OQ→, OR→)|。 -/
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

end NyushiMath
