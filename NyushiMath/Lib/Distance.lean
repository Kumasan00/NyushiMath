module

public import Mathlib

/-!
# 点と直線・点と平面の距離

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 点と直線の距離の公式：点 (x₀, y₀) と直線 ax + by + c = 0 の距離は |ax₀ + by₀ + c|/√(a² + b²)。
- 点と平面の距離の公式：点 (x₀, y₀, z₀) と平面 ax + by + cz + d = 0 の距離は
  |ax₀ + by₀ + cz₀ + d|/√(a² + b² + c²)。

円と直線・2円の位置関係は `NyushiMath/Lib/Circle.lean` にある。

距離は `Metric.infDist`（点と集合の距離）で書く。`ℝ × ℝ` の距離は max 距離なので，
座標平面・座標空間は `EuclideanSpace ℝ (Fin 2)`・`EuclideanSpace ℝ (Fin 3)` で書く。
-/

@[expose] public section

namespace NyushiMath

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 点と超平面の距離：a ≠ 0 のとき，点 p と超平面 ⟪a, x⟫ + c = 0 の距離は |⟪a, p⟫ + c|/‖a‖。
垂線の足 p - ((⟪a, p⟫ + c)/‖a‖²) a で最小になる。 -/
theorem infDist_hyperplane {a : E} (ha : a ≠ 0) (c : ℝ) (p : E) :
    Metric.infDist p {x | ⟪a, x⟫ + c = 0} = |⟪a, p⟫ + c| / ‖a‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set t := (⟪a, p⟫ + c) / ‖a‖ ^ 2 with ht
  -- 垂線の足 q は超平面上にあり，p との距離が |⟪a, p⟫ + c|/‖a‖。
  set q := p - t • a
  have hq : q ∈ {x | ⟪a, x⟫ + c = 0} := by
    simp only [Set.mem_ofPred_eq, q, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      ht]
    field_simp
    ring
  have hpq : dist p q = |⟪a, p⟫ + c| / ‖a‖ := by
    rw [dist_eq_norm, show p - q = t • a by simp [q], norm_smul, Real.norm_eq_abs, ht, abs_div,
      abs_of_pos (pow_pos hna 2)]
    field_simp
  refine le_antisymm (hpq ▸ Metric.infDist_le_dist_of_mem hq) ?_
  -- 超平面上の点 x について，|⟪a, p⟫ + c| = |⟪a, p - x⟫| ≤ ‖a‖‖p - x‖（コーシー・シュワルツ）。
  refine (Metric.le_infDist ⟨q, hq⟩).mpr fun x hx ↦ ?_
  rw [div_le_iff₀ hna, dist_eq_norm]
  have hx' : ⟪a, p⟫ + c = ⟪a, p - x⟫ := by
    rw [inner_sub_right]
    linarith [show ⟪a, x⟫ + c = 0 from hx]
  rw [hx', mul_comm]
  exact abs_real_inner_le_norm a (p - x)

/-- 点と直線の距離の公式：a ≠ 0 または b ≠ 0 のとき，点 P(x₀, y₀) と直線 ax + by + c = 0 の距離は
|ax₀ + by₀ + c|/√(a² + b²)。点と超平面の距離で座標平面の場合。 -/
theorem infDist_line (P : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    Metric.infDist P {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} =
      |a * P 0 + b * P 1 + c| / √(a ^ 2 + b ^ 2) := by
  have hv : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp at h0 h1
    tauto
  have hs : {X : EuclideanSpace ℝ (Fin 2) | a * X 0 + b * X 1 + c = 0} =
      {X | ⟪!₂[a, b], X⟫ + c = 0} := by
    ext X
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, mul_comm]
  rw [hs, infDist_hyperplane hv, EuclideanSpace.norm_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct, mul_comm]

/-- 点と平面の距離の公式：a, b, c のいずれかが 0 でないとき，点 P(x₀, y₀, z₀) と
平面 ax + by + cz + d = 0 の距離は |ax₀ + by₀ + cz₀ + d|/√(a² + b² + c²)。
点と超平面の距離で座標空間の場合。 -/
theorem infDist_plane (P : EuclideanSpace ℝ (Fin 3)) {a b c : ℝ} (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (d : ℝ) :
    Metric.infDist P {X : EuclideanSpace ℝ (Fin 3) | a * X 0 + b * X 1 + c * X 2 + d = 0} =
      |a * P 0 + b * P 1 + c * P 2 + d| / √(a ^ 2 + b ^ 2 + c ^ 2) := by
  have hv : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp at h0 h1 h2
    tauto
  have hs : {X : EuclideanSpace ℝ (Fin 3) | a * X 0 + b * X 1 + c * X 2 + d = 0} =
      {X | ⟪!₂[a, b, c], X⟫ + d = 0} := by
    ext X
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct, mul_comm]
  rw [hs, infDist_hyperplane hv, EuclideanSpace.norm_eq]
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct, mul_comm,
    add_assoc]

end NyushiMath
