module

public import Mathlib

/-!
# 方べきの定理（内積の形）とその逆

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 方べきの定理（内積の形）：中心 O，半径 r の円（球面）上の2点 A，B を通る直線上の点 P について，
  PA→・PB→ = OP² - r²（P の方べき。P が円の外側なら PA・PB，内側なら -PA・PB）。
- 方べきの定理の逆：円（球面）上の点 A と点 P を通る直線上の点 B について，
  PA→・PB→ = OP² - r² なら B も円（球面）上にある。PA→・PB→ = PC→・PD→ から4点 A，B，C，D が
  同一円周上にあることを示すときに，A，C，D を通る円について使う。

円・球面は `EuclideanGeometry.Sphere` で書く。Mathlib には距離の積の形（`mul_dist_eq_abs_power` など）
と，角が π のときの逆（`cospherical_of_mul_dist_eq_mul_dist_of_angle_eq_pi`）しかなく，内積（符号つき）
の形はない。
-/

@[expose] public section

namespace NyushiMath

open EuclideanGeometry RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- 方べきの定理（内積の形）：内積空間で，球面（円）s 上の2点 A，B を通る直線上の点 P について，
PA→・PB→ = OP² - r²（O は s の中心，r は半径）。A = B なら P = A で両辺とも 0。 -/
theorem inner_sub_sub_eq_of_mem_sphere {s : Sphere E} {P A B : E} (hA : A ∈ s) (hB : B ∈ s)
    (hP : P ∈ line[ℝ, A, B]) : ⟪A - P, B - P⟫ = dist P s.center ^ 2 - s.radius ^ 2 := by
  -- P = A + u(B - A) とおき，v = AB→，w = OA→ で表す。
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hP
  rw [mem_sphere, dist_eq_norm] at hA hB
  rw [AffineMap.lineMap_apply_module', dist_eq_norm,
    show A - (u • (B - A) + A) = -(u • (B - A)) by abel,
    show B - (u • (B - A) + A) = (1 - u) • (B - A) by module,
    show u • (B - A) + A - s.center = (A - s.center) + u • (B - A) by abel, ← hA,
    inner_neg_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  -- B が s 上にあることから 2 OA→・AB→ = -AB²。
  have h : ‖B - s.center‖ ^ 2 = ‖A - s.center‖ ^ 2 := by rw [hA, hB]
  rw [show B - s.center = (A - s.center) + (B - A) by abel, norm_add_sq_real] at h
  linear_combination -u * h

/-- 方べきの定理の逆：内積空間で，球面（円）s 上の点 A と点 P を通る直線上の点 B について，
PA→・PB→ = OP² - r²（O は s の中心，r は半径）なら B も s 上にある。 -/
theorem mem_sphere_of_inner_sub_sub_eq {s : Sphere E} {P A B : E} (hA : A ∈ s)
    (hB : B ∈ line[ℝ, P, A]) (h : ⟪A - P, B - P⟫ = dist P s.center ^ 2 - s.radius ^ 2) :
    B ∈ s := by
  -- B = P + u(A - P) とおき，a = PA→，w = OP→ で表す。
  obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hB
  rw [mem_sphere, dist_eq_norm] at hA ⊢
  have hr : 0 ≤ s.radius := hA ▸ norm_nonneg _
  rw [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, AffineMap.lineMap_apply_module',
    show u • (A - P) + P - s.center = u • (A - P) + (P - s.center) by abel, norm_add_sq_real,
    real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hA2 : ‖A - s.center‖ ^ 2 = s.radius ^ 2 := by rw [hA]
  rw [show A - s.center = (A - P) + (P - s.center) by abel, norm_add_sq_real] at hA2
  linear_combination u * hA2 + (u - 1) * h

end NyushiMath
