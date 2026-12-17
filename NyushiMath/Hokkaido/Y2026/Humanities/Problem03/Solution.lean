module

public import Mathlib
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Tetrahedron

/-!
# 北海道大学 2026年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hokkaido/Y2026/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Hokkaido.Y2026.Humanities.Problem03

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := !₂[0, 0, 0]

/-- 点 A(0, 1, 0)。 -/
def A : Space := !₂[0, 1, 0]

/-- 点 B(0, 1, 2)。 -/
def B : Space := !₂[0, 1, 2]

/-- 点 C(-1, 0, -2)。 -/
def C : Space := !₂[-1, 0, -2]

/-- 3 点 A, B, C を通る平面。 -/
noncomputable def plane : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-! ### (1) -/

/-- 平面の方向（平面に平行なベクトル全体）は AB→，AC→ で張られる。 -/
theorem direction_plane : plane.direction = Submodule.span ℝ {B - A, C - A} := by
  rw [plane, direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert A _)]
  simp [Set.image_insert_eq, Submodule.span_insert_zero]

/-- 点 H が平面上にあることは，実数 s，t を用いて AH→ = s AB→ + t AC→ と表せることと同値。 -/
theorem mem_plane_iff (H : Space) :
    H ∈ plane ↔ ∃ s t : ℝ, H - A = s • (B - A) + t • (C - A) := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
    (show A ∈ plane from mem_affineSpan ℝ (Set.mem_insert A _)) H, direction_plane,
    Submodule.mem_span_pair, vsub_eq_sub]
  simp only [eq_comm]

/-- 平面上の点 H に対し，AH→ = s AB→ + t AC→ を満たす実数 s, t が存在する。 -/
theorem exists_coeff {H : Space} (hH : H ∈ plane) :
    ∃ s t : ℝ, H - A = s • (B - A) + t • (C - A) :=
  (mem_plane_iff H).1 hH

/-- (1) 平面上の点 H が AH→ = s AB→ + t AC→ を満たすとき，H の座標は (-t, 1 - t, 2s - 2t)。 -/
theorem part1 (s t : ℝ) (H : Space) (_hH : H ∈ plane)
    (h : H - A = s • (B - A) + t • (C - A)) :
    H = !₂[-t, 1 - t, 2 * s - 2 * t] := by
  -- OH→ = OA→ + s AB→ + t AC→，AB→ = (0, 0, 2)，AC→ = (-1, -1, -2)
  have hOH : H = A + (s • (B - A) + t • (C - A)) := by
    rw [← h]
    abel
  rw [hOH]
  ext i
  fin_cases i <;> simp [A, B, C] <;> ring

/-! ### (2) -/

/-- 直線 OH が平面と直交することは，OH→ が平面内の平行でない2方向 AB→，AC→ の両方に垂直で
あることと同値。 -/
theorem perp_iff (H : Space) :
    line[ℝ, O, H].direction ⟂ plane.direction ↔
      inner ℝ (H - O) (B - A) = 0 ∧ inner ℝ (H - O) (C - A) = 0 := by
  rw [direction_affineSpan, vectorSpan_pair_rev, direction_plane, Submodule.isOrtho_span]
  simp

/-- (1) の H(-t, 1 - t, 2s - 2t) について，OH→ · AB→ = 2(2s - 2t) = 4s - 4t。 -/
theorem inner_AB (s t : ℝ) :
    inner ℝ (!₂[-t, 1 - t, 2 * s - 2 * t] - O) (B - A) = 4 * s - 4 * t := by
  simp [O, A, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  ring

/-- (1) の H(-t, 1 - t, 2s - 2t) について，OH→ · AC→ = t - (1 - t) - 2(2s - 2t) = 6t - 4s - 1。 -/
theorem inner_AC (s t : ℝ) :
    inner ℝ (!₂[-t, 1 - t, 2 * s - 2 * t] - O) (C - A) = 6 * t - 4 * s - 1 := by
  simp [O, A, C, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  ring

/-- (2) 平面上の点 H について，平面と直線 OH が直交するのは H = (-1/2, 1/2, 0) のときに限る。 -/
theorem part2 (H : Space) :
    H ∈ plane ∧ line[ℝ, O, H].direction ⟂ plane.direction ↔ H = !₂[-1 / 2, 1 / 2, 0] := by
  constructor
  · rintro ⟨hH, hperp⟩
    obtain ⟨s, t, h⟩ := exists_coeff hH
    rw [part1 s t H hH h] at hperp ⊢
    obtain ⟨h₁, h₂⟩ := (perp_iff _).1 hperp
    rw [inner_AB] at h₁
    rw [inner_AC] at h₂
    -- 4s - 4t = 0，6t - 4s - 1 = 0 より s = t = 1/2
    obtain rfl : t = 1 / 2 := by linarith
    obtain rfl : s = 1 / 2 := by linarith
    ext i
    fin_cases i <;> simp <;> norm_num
  · rintro rfl
    -- s = t = 1/2 のとき AH→ = (1/2)AB→ + (1/2)AC→
    have h : (!₂[-1 / 2, 1 / 2, 0] : Space) - A =
        (1 / 2 : ℝ) • (B - A) + (1 / 2 : ℝ) • (C - A) := by
      ext i
      fin_cases i <;> simp [A, B, C] <;> norm_num
    have hH := (mem_plane_iff _).2 ⟨_, _, h⟩
    refine ⟨hH, (perp_iff _).2 ?_⟩
    rw [part1 _ _ _ hH h, inner_AB, inner_AC]
    constructor <;> norm_num

/-! ### (3) -/

/-- A，B，C は一直線上にない：AB→ = (0, 0, 2)，AC→ = (-1, -1, -2) は平行でない。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (Set.mem_insert A _)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv B (by simp)
  obtain ⟨q, hq⟩ := hv C (by simp)
  have hr0 : r * v 0 = 0 := by
    have := congrArg (· 0) hr
    simp only [Fin.isValue, B, Matrix.cons_val_zero, A, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, add_zero, zero_eq_mul] at this
    rcases this with h | h <;> simp [h]
  have hr2 : r * v 2 = 2 := by
    have := congrArg (· 2) hr
    simp [A, B] at this
    linarith
  have hq0 : q * v 0 = -1 := by
    have := congrArg (· 0) hq
    simp [A, C] at this
    linarith
  -- r v→ = AB→ の x 成分は 0，q v→ = AC→ の x 成分は -1 なので r = 0 となり，z 成分 2 に矛盾
  have e₀ : q * (r * v 0) = r * (q * v 0) := by ring
  rw [hr0, hq0] at e₀
  have hr : r = 0 := by linarith
  rw [hr, zero_mul] at hr2
  norm_num at hr2

/-- △ABC の面積は (1/2)√(|AB→|²|AC→|² - (AB→ · AC→)²) = (1/2)√(4·6 - (-4)²) = √2。 -/
theorem area_ABC :
    1 / 2 * √(‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - inner ℝ (B -ᵥ A) (C -ᵥ A) ^ 2) = √2 := by
  have hB : ‖B -ᵥ A‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [A, B, Fin.sum_univ_three]
    norm_num
  have hC : ‖C -ᵥ A‖ ^ 2 = 6 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [A, C, Fin.sum_univ_three]
    norm_num
  have hBC : inner ℝ (B -ᵥ A) (C -ᵥ A) = -4 := by
    simp [A, B, C, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
    norm_num
  rw [hB, hC, hBC, show (4 * 6 - (-4) ^ 2 : ℝ) = 2 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- O と平面の距離は垂線の長さ OH：(2) の H(-1/2, 1/2, 0) は平面上にあり，OH→ ⟂ 平面。 -/
theorem infDist_O_eq_dist : Metric.infDist O plane = dist O !₂[-1 / 2, 1 / 2, 0] := by
  obtain ⟨hH, hperp⟩ := (part2 _).2 rfl
  refine NyushiMath.infDist_affineSubspace_eq_dist hH ?_
  exact Submodule.isOrtho_iff_le.1 hperp
    (AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _))

/-- OH = √((-1/2)² + (1/2)² + 0²) = √2/2。 -/
theorem dist_OH : dist O !₂[-1 / 2, 1 / 2, 0] = √2 / 2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [O, one_div, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, dist_zero, norm_div,
    norm_neg, norm_one, Real.norm_ofNat, inv_pow, Matrix.cons_val_one, norm_inv, Matrix.cons_val,
    dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [show ((2 ^ 2)⁻¹ + (2 ^ 2)⁻¹ : ℝ) = (√2 / 2) ^ 2 by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

/-- (3) 四面体 OABC（4 点 O, A, B, C の凸包）の体積は 1/3。 -/
theorem part3 : (volume (convexHull ℝ ({O, A, B, C} : Set Space))).toReal = 1 / 3 := by
  -- 底面 △ABC，高さ OH として (1/3)·√2·(√2/2) = 1/3
  rw [show ({O, A, B, C} : Set Space) = {A, B, C, O} by
      ext X
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto,
    NyushiMath.volume_tetrahedron_base_height A B C O affineIndependent_ABC]
  change 1 / 3 * (1 / 2 * √(‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - inner ℝ (B -ᵥ A) (C -ᵥ A) ^ 2)) *
    Metric.infDist O (plane : Set Space) = 1 / 3
  rw [area_ABC, infDist_O_eq_dist, dist_OH]
  linear_combination (1 / 6 : ℝ) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-! ### 別解 -/

namespace Alt.BaseOAB

/-- O，A，B は一直線上にない：OA→ = (0, 1, 0)，OB→ = (0, 1, 2) は平行でない。 -/
theorem affineIndependent_OAB : AffineIndependent ℝ ![O, A, B] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (Set.mem_insert O _)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv A (by simp)
  obtain ⟨q, hq⟩ := hv B (by simp)
  have hr1 : r * v 1 = 1 := by
    have := congrArg (· 1) hr
    simp [O, A] at this
    linarith
  have hr2 : r * v 2 = 0 := by
    have := congrArg (· 2) hr
    simp only [Fin.isValue, A, Matrix.cons_val, O, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, add_zero, zero_eq_mul] at this
    rcases this with h | h <;> simp [h]
  have hq2 : q * v 2 = 2 := by
    have := congrArg (· 2) hq
    simp [O, B] at this
    linarith
  -- r v→ = OA→ の z 成分は 0，q v→ = OB→ の z 成分は 2 なので r = 0 となり，y 成分 1 に矛盾
  have e₂ : q * (r * v 2) = r * (q * v 2) := by ring
  rw [hr2, hq2] at e₂
  have hr : r = 0 := by linarith
  rw [hr, zero_mul] at hr1
  norm_num at hr1

/-- △OAB の面積は (1/2)√(|OA→|²|OB→|² - (OA→ · OB→)²) = (1/2)√(1·5 - 1²) = 1
（OA = 1，AB = 2，OA ⟂ AB の直角三角形）。 -/
theorem area_OAB :
    1 / 2 * √(‖A -ᵥ O‖ ^ 2 * ‖B -ᵥ O‖ ^ 2 - inner ℝ (A -ᵥ O) (B -ᵥ O) ^ 2) = 1 := by
  have hA : ‖A -ᵥ O‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [O, A, Fin.sum_univ_three]
  have hB : ‖B -ᵥ O‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [O, B, Fin.sum_univ_three]
    norm_num
  have hAB : inner ℝ (A -ᵥ O) (B -ᵥ O) = 1 := by
    simp [O, A, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  rw [hA, hB, hAB, show (1 * 5 - 1 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- 平面 OAB の方向は OA→，OB→ で張られる。 -/
theorem direction_OAB :
    (affineSpan ℝ {O, A, B}).direction = Submodule.span ℝ {A - O, B - O} := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert O _)]
  simp [Set.image_insert_eq, Submodule.span_insert_zero]

/-- C と平面 OAB（平面 x = 0）の距離は，C から下ろした垂線の足 (0, 0, -2) までの距離：
(0, 0, -2) は平面 OAB 上にあり（OA→ - OB→ の終点），C から (0, 0, -2) へのベクトル (1, 0, 0) は
OA→，OB→ に垂直。 -/
theorem infDist_C_eq_dist :
    Metric.infDist C (affineSpan ℝ {O, A, B}) = dist C !₂[0, 0, -2] := by
  have hO : O ∈ affineSpan ℝ {O, A, B} := mem_affineSpan ℝ (Set.mem_insert O _)
  refine NyushiMath.infDist_affineSubspace_eq_dist ?_ ?_
  · rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hO, direction_OAB,
      Submodule.mem_span_pair]
    refine ⟨1, -1, ?_⟩
    ext i
    fin_cases i <;> simp [O, A, B]
  · rw [direction_OAB, Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hu
    simp [O, A, B, C, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]

/-- C(-1, 0, -2) と (0, 0, -2) の距離は 1。 -/
theorem dist_C : dist C !₂[0, 0, -2] = 1 := by
  rw [EuclideanSpace.dist_eq]
  simp [C, Fin.sum_univ_three]

/-- (3) 別解（底面 △OAB）：四面体 OABC の体積は 1/3。底面 △OAB の面積 1，高さ（C と平面 x = 0 の
距離）1 として (1/3)·1·1 = 1/3。 -/
theorem part3 : (volume (convexHull ℝ ({O, A, B, C} : Set Space))).toReal = 1 / 3 := by
  rw [NyushiMath.volume_tetrahedron_base_height O A B C affineIndependent_OAB]
  change 1 / 3 * (1 / 2 * √(‖A -ᵥ O‖ ^ 2 * ‖B -ᵥ O‖ ^ 2 - inner ℝ (A -ᵥ O) (B -ᵥ O) ^ 2)) *
    Metric.infDist C (affineSpan ℝ {O, A, B} : Set Space) = 1 / 3
  rw [area_OAB, infDist_C_eq_dist, dist_C]
  norm_num

end Alt.BaseOAB

namespace Alt.Determinant

/-- (3) 別解（行列式）：四面体 OABC の体積は 1/3。四面体の体積は
(1/6)|det(OA→, OB→, OC→)| = (1/6)|det((0, 1, 0), (0, 1, 2), (-1, 0, -2))| = (1/6)·|-2| = 1/3。 -/
theorem part3 : (volume (convexHull ℝ ({O, A, B, C} : Set Space))).toReal = 1 / 3 := by
  rw [NyushiMath.volume_tetrahedron]
  simp [O, A, B, C, Matrix.det_fin_three]
  norm_num

end Alt.Determinant

end NyushiMath.Hokkaido.Y2026.Humanities.Problem03
