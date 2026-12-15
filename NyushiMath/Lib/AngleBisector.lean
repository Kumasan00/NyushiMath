module

public import Mathlib

/-!
# 角の二等分線の定理

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 三角形 DAC で，∠ADC の二等分線と辺 AC の交点を E とすると AE : EC = DA : DC。

平面・空間をまとめて内積空間の点で示す。証明は正弦定理
（`EuclideanGeometry.sin_angle_mul_dist_eq_sin_angle_mul_dist`）を △DAE，△DCE に使う。
-/

@[expose] public section

namespace NyushiMath

open EuclideanGeometry Real

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- 角の二等分線の定理：三角形 DAC（D，A，C は一直線上にない）で，辺 AC 上（両端を除く）の点 E
について DE が ∠ADC を2等分するならば AE : EC = DA : DC。 -/
theorem dist_mul_dist_eq_of_angle_eq_angle {A C D E : P} (hD : ¬Collinear ℝ {D, A, C})
    (hE : Sbtw ℝ A E C) (hθ : ∠ A D E = ∠ E D C) :
    dist A E * dist D C = dist E C * dist D A := by
  -- D，A，E は一直線上にない（D が直線 AE，すなわち直線 AC 上にあることになる）。
  have hDAE : ¬Collinear ℝ {A, E, D} := fun h ↦ hD <| collinear_insert_of_mem_affineSpan_pair <|
    affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A C) hE.wbtw.mem_affineSpan
      (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hE.ne_left.symm)
  have ht := sin_ne_zero_of_not_collinear hDAE
  -- 正弦定理：sin∠EDA · DA = sin∠AED · AE，sin∠EDC · DC = sin∠CED · CE。
  have h₁ := sin_angle_mul_dist_eq_sin_angle_mul_dist E D A
  have h₂ := sin_angle_mul_dist_eq_sin_angle_mul_dist E D C
  -- ∠AED + ∠DEC = π なので sin∠AED = sin∠CED。
  have hpi := angle_add_angle_eq_pi_of_angle_eq_pi D hE.angle₁₂₃_eq_pi
  have hsin : sin (∠ C E D) = sin (∠ A E D) := by
    rw [angle_comm C E D, show ∠ D E C = π - ∠ A E D by rw [angle_comm A E D]; linarith,
      sin_pi_sub]
  rw [angle_comm E D A, hθ] at h₁
  rw [hsin] at h₂
  have : sin (∠ A E D) * (dist A E * dist D C - dist E C * dist D A) = 0 := by
    rw [dist_comm E C]
    linear_combination dist D A * h₂ - dist D C * h₁
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ht)

end NyushiMath
