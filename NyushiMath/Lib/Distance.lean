module

public import Mathlib

/-!
# 点と直線・点と平面の距離

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 点と直線の距離の公式：点 (x₀, y₀) と直線 ax + by + c = 0 の距離は |ax₀ + by₀ + c|/√(a² + b²)。
- 点と平面の距離の公式：点 (x₀, y₀, z₀) と平面 ax + by + cz + d = 0 の距離は
  |ax₀ + by₀ + cz₀ + d|/√(a² + b² + c²)。
- 点と直線・平面の距離は垂線の長さ：点 P から直線・平面に下ろした垂線の足を H とすると，
  P と直線・平面の距離は PH。
- 2点を通る直線の方程式：相異なる2点 B, C が直線 ax + by + c = 0 上にあれば，直線 BC はこの直線。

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

/-- 点と直線・平面の距離は垂線の長さ：集合 s 上の点 h について，s 上のすべての点 x で
⟪p - h, x - h⟫ = 0（PH→ ⊥ HX→）なら，p と s の距離は PH。s 上の点 x について
PX² = PH² + HX² ≥ PH²（三平方の定理）。 -/
theorem infDist_eq_dist_of_inner_eq_zero {s : Set E} {p h : E} (hh : h ∈ s)
    (hp : ∀ x ∈ s, ⟪p - h, x - h⟫ = 0) : Metric.infDist p s = dist p h := by
  refine le_antisymm (Metric.infDist_le_dist_of_mem hh)
    ((Metric.le_infDist ⟨h, hh⟩).2 fun x hx ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, show p - x = (p - h) - (x - h) by abel]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sub_sq_real (p - h), hp x hx]
  nlinarith [sq_nonneg ‖x - h‖]

/-- 点と平面（直線）の距離は垂線の長さ：平面（直線）s 上の点 h について，PH→ が s に垂直
（p - h ∈ s.directionᗮ）なら，p と s の距離は PH。`infDist_eq_dist_of_inner_eq_zero` で
s がアフィン部分空間の場合。 -/
theorem infDist_affineSubspace_eq_dist {s : AffineSubspace ℝ E} {p h : E} (hh : h ∈ s)
    (hp : p - h ∈ s.directionᗮ) : Metric.infDist p s = dist p h :=
  infDist_eq_dist_of_inner_eq_zero hh fun _ hx ↦
    Submodule.inner_left_of_mem_orthogonal (AffineSubspace.vsub_mem_direction hx hh) hp

/-- 点と直線の距離は垂線の長さ：直線 AB 上の点 h について，⟪p - h, B - A⟫ = 0（PH ⊥ AB）なら，
p と直線 AB の距離は PH。`infDist_affineSubspace_eq_dist` で s が直線 AB の場合。 -/
theorem infDist_line_eq_dist {A B p h : E} (hh : h ∈ line[ℝ, A, B])
    (hp : ⟪p - h, B - A⟫ = 0) : Metric.infDist p (line[ℝ, A, B] : Set E) = dist p h := by
  refine infDist_affineSubspace_eq_dist hh ?_
  rw [direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_orthogonal_singleton_iff_inner_right,
    vsub_eq_sub, real_inner_comm, hp]

/-- 2点を通る直線の方程式：相異なる2点 B, C が直線 ax + by + c = 0（(a, b) ≠ (0, 0)）上にあれば，
直線 BC はこの直線。 -/
theorem line_eq_setOf {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {B C : EuclideanSpace ℝ (Fin 2)}
    (hBC : B ≠ C) (hB : a * B 0 + b * B 1 + c = 0) (hC : a * C 0 + b * C 1 + c = 0) :
    (line[ℝ, B, C] : Set (EuclideanSpace ℝ (Fin 2))) = {X | a * X 0 + b * X 1 + c = 0} := by
  ext X
  simp only [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq, Set.mem_ofPred_eq]
  constructor
  · -- X = B + t BC→ なら，aX₀ + bX₁ + c = (1 - t)(aB₀ + bB₁ + c) + t(aC₀ + bC₁ + c) = 0。
    rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 - t) * hB + t * hC
  · -- BX→，BC→ はともに (a, b) に垂直なので平行で，BX→ = t BC→（t = BX→·BC→/|BC→|²）。
    intro hX
    have hu : (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 ≠ 0 := by
      intro h
      refine hBC (PiLp.ext fun i ↦ ?_)
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (C 0 - B 0), sq_nonneg (C 1 - B 1)]
    have hcross : (X 0 - B 0) * (C 1 - B 1) - (X 1 - B 1) * (C 0 - B 0) = 0 := by
      rcases hab with ha | hb
      · refine (mul_eq_zero.1 ?_).resolve_left ha
        linear_combination (C 1 - B 1) * hX - (X 1 - B 1) * hC + (X 1 - C 1) * hB
      · refine (mul_eq_zero.1 ?_).resolve_left hb
        linear_combination -(C 0 - B 0) * hX + (X 0 - B 0) * hC - (X 0 - C 0) * hB
    set t := ((X 0 - B 0) * (C 0 - B 0) + (X 1 - B 1) * (C 1 - B 1)) /
      ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2)
    have h0 : t * (C 0 - B 0) = X 0 - B 0 := by
      rw [div_mul_eq_mul_div, div_eq_iff hu]
      linear_combination (-(C 1 - B 1)) * hcross
    have h1 : t * (C 1 - B 1) = X 1 - B 1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hu]
      linear_combination (C 0 - B 0) * hcross
    refine ⟨t, PiLp.ext fun i ↦ ?_⟩
    fin_cases i <;> simp [AffineMap.lineMap_apply_module]
    · linear_combination h0
    · linear_combination h1

end NyushiMath
