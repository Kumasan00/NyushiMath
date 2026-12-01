module

public import Mathlib
public import NyushiMath.Lib.Integral

/-!
# 三角形の面積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 三角形の面積公式 S = ½|x₁y₂ - x₂y₁|。原点 O と 2点 (x₁, y₁), (x₂, y₂) の形で示し，
  一般の3点 A, B, C は平行移動で AB→ = (x₁, y₁), AC→ = (x₂, y₂) の場合に帰着する。
  三角形は3頂点の凸包 `convexHull`，面積は `volume` で表す。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory Set Pointwise

/-- 三角形の面積公式：原点 O と 2点 P(x₁, y₁), Q(x₂, y₂) を頂点とする三角形の面積は
½|x₁y₂ - x₂y₁|。 -/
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

end NyushiMath
