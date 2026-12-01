module

public import Mathlib
public import TodaiMath.Lib.Integral

/-!
# 三角形の面積

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 三角形の面積公式 S = ½|x₁y₂ - x₂y₁|（AB→ = (x₁, y₁), AC→ = (x₂, y₂)）。
  三角形は3頂点の凸包 `convexHull`，面積は `volume` で表す。
-/

@[expose] public section

namespace TodaiMath

open MeasureTheory Set Pointwise

/-- 三角形の面積公式：3点 A, B, C を頂点とする三角形の面積は，
AB→ = (x₁, y₁), AC→ = (x₂, y₂) として ½|x₁y₂ - x₂y₁|。 -/
theorem area_triangle (A B C : ℝ × ℝ) :
    (volume (convexHull ℝ {A, B, C})).toReal =
      |(B.1 - A.1) * (C.2 - A.2) - (C.1 - A.1) * (B.2 - A.2)| / 2 := by
  -- 基準三角形 (0, 0), (1, 0), (0, 1) の面積は 1/2：
  -- 0 ≤ x ≤ 1, 0 ≤ y ≤ 1 - x の部分として積分する。
  have hunit : (volume (convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (0, 1)})).toReal = 1 / 2 := by
    have hT : convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (0, 1)} =
        {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (1 - p.1)} := by
      apply Subset.antisymm
      · have hconv : {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (1 - p.1)} =
            {p | 0 ≤ p.1} ∩ {p | 0 ≤ p.2} ∩ {p | p.1 + p.2 ≤ 1} := by
          ext p
          simp only [mem_ofPred_eq, mem_Icc, mem_inter_iff]
          constructor
          · rintro ⟨⟨h₁, -⟩, h₂, h₃⟩
            exact ⟨⟨h₁, h₂⟩, by linarith⟩
          · rintro ⟨⟨h₁, h₂⟩, h₃⟩
            exact ⟨⟨h₁, by linarith⟩, h₂, by linarith⟩
        apply convexHull_min
        · intro p hp
          simp only [mem_insert_iff, mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num
        · rw [hconv]
          exact ((convex_halfSpace_ge (LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
            (convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0)).inter
            (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear 1)
      · rintro ⟨x, y⟩ ⟨⟨hx, -⟩, hy, hxy⟩
        simp only at hy hxy
        rw [convexHull_insert (by simp), convexHull_pair, mem_convexJoin]
        rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | h0
        · obtain rfl : x = 0 := by linarith
          obtain rfl : y = 0 := by linarith
          exact ⟨0, rfl, (1, 0), left_mem_segment _ _ _, left_mem_segment _ _ _⟩
        · have hne : x + y ≠ 0 := h0.ne'
          refine ⟨0, rfl, ((x + y)⁻¹ * x, (x + y)⁻¹ * y), ⟨(x + y)⁻¹ * x, (x + y)⁻¹ * y,
            mul_nonneg (inv_nonneg.2 h0.le) hx, mul_nonneg (inv_nonneg.2 h0.le) hy,
            by field_simp, by simp⟩, ⟨1 - (x + y), x + y, by linarith, h0.le, by ring, ?_⟩⟩
          ext <;> simp <;> field_simp
    rw [hT, area_between (f := fun _ ↦ 0) (g := fun x ↦ 1 - x)
      measurable_const (by fun_prop) zero_le_one continuous_const.integrableOn_Icc
      (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).integrableOn_Icc (fun x hx ↦ by simp [hx.2])]
    simp only [sub_zero]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id]
    norm_num
  -- 基本ベクトルを AB→, AC→ に移す線形写像 L で，基準三角形を平行移動したものの像になる。
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (B - A) + (LinearMap.snd ℝ ℝ ℝ).smulRight (C - A) with hL
  have hdet : LinearMap.det L = (B.1 - A.1) * (C.2 - A.2) - (C.1 - A.1) * (B.2 - A.2) := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
  have h : convexHull ℝ {A, B, C} =
      A +ᵥ (L '' convexHull ℝ {(0 : ℝ × ℝ), (1, 0), (0, 1)}) := by
    rw [LinearMap.image_convexHull, ← convexHull_vadd]
    congr 1
    simp [Set.image_insert_eq, hL, Set.vadd_set_insert]
  rw [h, measure_vadd, Measure.addHaar_image_linearMap, ENNReal.toReal_mul, hdet,
    ENNReal.toReal_ofReal (abs_nonneg _), hunit]
  ring

end TodaiMath
