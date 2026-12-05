module

public import Mathlib

/-!
# ベクトルのなす角

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 角 ∠BAC の余弦を成分で表す式：AB · AC cos A = AB→ と AC→ の成分ごとの積の和。
  一般の次元で示し，座標平面（x₁x₂ + y₁y₂）と座標空間（x₁x₂ + y₁y₂ + z₁z₂）の場合も置く。
- 座標平面上の角 ∠BAC の正弦・正接を成分で表す式：AB→ = (x₁, y₁)，AC→ = (x₂, y₂) として
  AB · AC sin A = |x₁y₂ - x₂y₁|，
  x₁x₂ + y₁y₂ ≠ 0（A が直角でない）のとき tan A = |x₁y₂ - x₂y₁|/(x₁x₂ + y₁y₂)。
  Mathlib には内積とノルムで表した `InnerProductGeometry.cos_angle_mul_norm_mul_norm`，
  `InnerProductGeometry.sin_angle_mul_norm_mul_norm` がある。
  2直線の傾きから tan(α - β) で求める式と違い，鈍角もそのまま扱える。
-/

@[expose] public section

namespace NyushiMath

open EuclideanGeometry Real

/-- なす角の余弦（成分表示）：座標空間 ℝⁿ の3点 A, B, C について
AB · AC cos∠BAC = Σᵢ (Bᵢ - Aᵢ)(Cᵢ - Aᵢ)。 -/
theorem cos_angle_mul_dist_mul_dist {n : ℕ} (A B C : EuclideanSpace ℝ (Fin n)) :
    cos (∠ B A C) * (dist A B * dist A C) = ∑ i, (B i - A i) * (C i - A i) := by
  rw [EuclideanGeometry.angle, dist_comm A B, dist_comm A C, dist_eq_norm, dist_eq_norm,
    vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.cos_angle_mul_norm_mul_norm,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, PiLp.sub_apply, star_trivial, WithLp.ofLp_sub, Pi.sub_apply, mul_comm]

/-- なす角の余弦（成分表示）：座標平面上の3点 A, B, C について，AB→ = (x₁, y₁)，AC→ = (x₂, y₂)
とすると AB · AC cos∠BAC = x₁x₂ + y₁y₂。`cos_angle_mul_dist_mul_dist` で座標平面の場合。 -/
theorem cos_angle_mul_dist_mul_dist_fin_two (A B C : EuclideanSpace ℝ (Fin 2)) :
    cos (∠ B A C) * (dist A B * dist A C) =
      (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) := by
  rw [cos_angle_mul_dist_mul_dist, Fin.sum_univ_two]

/-- なす角の余弦（成分表示）：座標空間の3点 A, B, C について，AB→ = (x₁, y₁, z₁)，
AC→ = (x₂, y₂, z₂) とすると AB · AC cos∠BAC = x₁x₂ + y₁y₂ + z₁z₂。
`cos_angle_mul_dist_mul_dist` で座標空間の場合。 -/
theorem cos_angle_mul_dist_mul_dist_fin_three (A B C : EuclideanSpace ℝ (Fin 3)) :
    cos (∠ B A C) * (dist A B * dist A C) =
      (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) + (B 2 - A 2) * (C 2 - A 2) := by
  rw [cos_angle_mul_dist_mul_dist, Fin.sum_univ_three]

/-- なす角の正弦（成分表示）：座標平面上の3点 A, B, C について，AB→ = (x₁, y₁)，AC→ = (x₂, y₂)
とすると AB · AC sin∠BAC = |x₁y₂ - x₂y₁|。 -/
theorem sin_angle_mul_dist_mul_dist (A B C : EuclideanSpace ℝ (Fin 2)) :
    sin (∠ B A C) * (dist A B * dist A C) =
      |(B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)| := by
  rw [EuclideanGeometry.angle, dist_comm A B, dist_comm A C, dist_eq_norm, dist_eq_norm,
    vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.sin_angle_mul_norm_mul_norm,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, ← Real.sqrt_sq_eq_abs]
  simp only [dotProduct, Fin.sum_univ_two, PiLp.sub_apply, star_trivial, WithLp.ofLp_sub,
    Pi.sub_apply]
  congr 1
  ring

/-- なす角の正接（成分表示）：座標平面上の3点 A, B, C について，AB→ = (x₁, y₁)，AC→ = (x₂, y₂)
とし，x₁x₂ + y₁y₂ ≠ 0（∠BAC が直角でない）とすると tan∠BAC = |x₁y₂ - x₂y₁|/(x₁x₂ + y₁y₂)。 -/
theorem tan_angle (A B C : EuclideanSpace ℝ (Fin 2))
    (h : (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) ≠ 0) :
    tan (∠ B A C) = |(B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)| /
      ((B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1)) := by
  have hd : dist A B * dist A C ≠ 0 := by
    intro h0
    apply h
    rw [← cos_angle_mul_dist_mul_dist_fin_two, h0, mul_zero]
  rw [tan_eq_sin_div_cos, ← sin_angle_mul_dist_mul_dist, ← cos_angle_mul_dist_mul_dist_fin_two,
    mul_div_mul_right _ _ hd]

end NyushiMath
