module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 三角形の面積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 三角形の面積公式 S = ½|x₁y₂ - x₂y₁|。原点 O と 2点 (x₁, y₁), (x₂, y₂) の形で示し，
  一般の3点 A, B, C は平行移動で AB→ = (x₁, y₁), AC→ = (x₂, y₂) の場合に帰着する。
  三角形は3頂点の凸包 `convexHull`，面積は `volume` で表す。
- 三角形の面積公式 S = ½√(|AB→|²|AC→|² - (AB→·AC→)²)，S = ½ AB · AC sin A，
  正三角形の面積 S = (√3/4)a²。
  角を使うので，座標平面を `EuclideanSpace ℝ (Fin 2)` で表した形で示す。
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
      measurable_const (by fun_prop) zero_le_one continuous_const.integrableOn_Icc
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

open RealInnerProductSpace in
/-- 三角形の面積公式（ベクトル）：座標平面上の3点 A, B, C を頂点とする三角形の面積は
½√(|AB→|²|AC→|² - (AB→·AC→)²)。 -/
theorem area_triangle_inner (A B C : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ {A, B, C})).toReal =
      √(‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - ⟪B - A, C - A⟫ ^ 2) / 2 := by
  -- 座標 (x, y) ↦ !₂[x, y] は体積を保つので，`ℝ × ℝ` の場合に帰着する。
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he : MeasurePreserving e :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ :=
    (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).prod
      (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hpre : e ⁻¹' convexHull ℝ {A, B, C} = L '' convexHull ℝ {A, B, C} := by
    rw [Set.image_eq_preimage_of_inverse (f := L) (g := e)]
    · intro X
      ext i
      fin_cases i <;> rfl
    · intro q
      rfl
  have hL (X : EuclideanSpace ℝ (Fin 2)) : L X = (X 0, X 1) := rfl
  rw [← he.measure_preimage_equiv, hpre, LinearMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, hL]
  rw [area_triangle, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, dotProduct, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, star_trivial]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← Real.sqrt_sq_eq_abs]
  congr 2
  ring

open EuclideanGeometry in
/-- 三角形の面積公式：座標平面上の3点 A, B, C を頂点とする三角形の面積は ½ AB · AC sin A。 -/
theorem area_triangle_sin (A B C : EuclideanSpace ℝ (Fin 2)) :
    (volume (convexHull ℝ {A, B, C})).toReal = dist A B * dist A C * Real.sin (∠ B A C) / 2 := by
  rw [area_triangle_inner, EuclideanGeometry.angle, dist_comm A B, dist_comm A C, dist_eq_norm,
    dist_eq_norm, vsub_eq_sub, vsub_eq_sub, mul_comm (_ * _),
    InnerProductGeometry.sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring_nf

open RealInnerProductSpace in
/-- 正三角形の面積：座標平面上の1辺 a の正三角形 ABC の面積は (√3/4)a²。
`area_triangle_inner` で |AB→| = |AC→| = a，AB→·AC→ = a²/2 の場合。 -/
theorem area_equilateral (A B C : EuclideanSpace ℝ (Fin 2)) {a : ℝ} (hAB : dist A B = a)
    (hBC : dist B C = a) (hCA : dist C A = a) :
    (volume (convexHull ℝ {A, B, C})).toReal = √3 / 4 * a ^ 2 := by
  have ha : 0 ≤ a := hAB ▸ dist_nonneg
  have hb : ‖B - A‖ = a := by rw [← dist_eq_norm, dist_comm, hAB]
  have hc : ‖C - A‖ = a := by rw [← dist_eq_norm, hCA]
  -- AB→·AC→ = (|AB→|² + |AC→|² - |BC→|²)/2 = a²/2。
  have hi : ⟪B - A, C - A⟫ = a ^ 2 / 2 := by
    have h := norm_sub_sq_real (B - A) (C - A)
    rw [show B - A - (C - A) = B - C by abel, ← dist_eq_norm, hBC, hb, hc] at h
    linarith
  rw [area_triangle_inner, hb, hc, hi,
    show a ^ 2 * a ^ 2 - (a ^ 2 / 2) ^ 2 = (√3 / 2 * a ^ 2) ^ 2 by
      linear_combination -a ^ 4 / 4 * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num),
    Real.sqrt_sq (by positivity)]
  ring

end NyushiMath
