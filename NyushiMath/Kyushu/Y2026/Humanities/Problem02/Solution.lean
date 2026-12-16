module

public import Mathlib
import NyushiMath.Lib.Tetrahedron

/-!
# 九州大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kyushu/Y2026/Humanities/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Kyushu.Y2026.Humanities.Problem02

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 原点 O。 -/
def O : Space := 0

/-- 点 A(1, 1, 1)，B(2, 2, 0)，C(4, 2, 2)。 -/
def A : Space := !₂[1, 1, 1]
@[inherit_doc A] def B : Space := !₂[2, 2, 0]
@[inherit_doc A] def C : Space := !₂[4, 2, 2]

/-- 球面 S: (x - 1)² + (y + 1)² + (z + 1)² = 1。 -/
def S : Set Space := {X | (X 0 - 1) ^ 2 + (X 1 + 1) ^ 2 + (X 2 + 1) ^ 2 = 1}

/-- 平面 α：3 点 A，B，C を通る平面。 -/
noncomputable def α : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 点 P の条件：P は S 上にあり，直線 OP は α と直交し，P の y 座標は -1 以下。 -/
def IsP (P : Space) : Prop :=
  P ∈ S ∧ line[ℝ, O, P].direction ⟂ α.direction ∧ P 1 ≤ -1

/-- 点 P から α に下ろした垂線：P を通り，方向が α の方向の直交補空間であるもの。 -/
noncomputable def perpLine (P : Space) : AffineSubspace ℝ Space :=
  AffineSubspace.mk' P α.directionᗮ

/-- 点 H は，P から α に下ろした垂線と α の交点。 -/
def IsH (P H : Space) : Prop := H ∈ perpLine P ∧ H ∈ α

/-! ### (1) -/

/-- α の方向（α に平行なベクトル全体）は AB→，AC→ で張られる。 -/
theorem direction_α : α.direction = Submodule.span ℝ {B -ᵥ A, C -ᵥ A} := by
  rw [α, direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert A _)]
  simp [Set.image_insert_eq, Submodule.span_insert_zero]

/-- ベクトル v が α に垂直であることは，v が AB→，AC→ の両方に垂直であることと同値。 -/
theorem mem_orthogonal_direction_iff_inner (v : Space) :
    v ∈ α.directionᗮ ↔ inner ℝ (B -ᵥ A) v = 0 ∧ inner ℝ (C -ᵥ A) v = 0 := by
  rw [direction_α, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact ⟨h _ (Submodule.subset_span (by simp)), h _ (Submodule.subset_span (by simp))⟩
  · rintro ⟨h₁, h₂⟩ u hu
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hu
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h₁, h₂]
    ring

/-- α の法線ベクトルは n→ = (1, -2, -1)：v が α に垂直であることは，v が (1, -2, -1) の実数倍で
あることと同値。 -/
theorem mem_orthogonal_direction_iff (v : Space) :
    v ∈ α.directionᗮ ↔ ∃ k : ℝ, v = k • !₂[1, -2, -1] := by
  rw [mem_orthogonal_direction_iff_inner]
  have hAB : inner ℝ (B -ᵥ A) v = v 0 + v 1 - v 2 := by
    simp [A, B, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
    ring
  have hAC : inner ℝ (C -ᵥ A) v = 3 * v 0 + v 1 + v 2 := by
    simp [A, C, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
    ring
  rw [hAB, hAC]
  constructor
  · rintro ⟨h₁, h₂⟩
    -- 2 式を足して v₁ = -2v₀，第 1 式から v₂ = -v₀
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨k, rfl⟩
    simp
    constructor <;> ring

/-- 直線 OP が α と直交することは，OP→ が α の法線ベクトル (1, -2, -1) の実数倍であること，
すなわち実数 k を用いて OP→ = k(1, -2, -1) と表せることと同値。 -/
theorem perp_iff (P : Space) :
    line[ℝ, O, P].direction ⟂ α.direction ↔ ∃ k : ℝ, P = k • !₂[1, -2, -1] := by
  rw [direction_affineSpan, vectorSpan_pair, Submodule.isOrtho_iff_le,
    Submodule.span_singleton_le_iff_mem, ← neg_vsub_eq_vsub_rev, Submodule.neg_mem_iff,
    mem_orthogonal_direction_iff]
  simp [O]

/-- P(k, -2k, -k) が S 上にあることは，3k² - 4k + 1 = (3k - 1)(k - 1) = 0 と同値。 -/
theorem smul_mem_S_iff (k : ℝ) :
    k • (!₂[1, -2, -1] : Space) ∈ S ↔ (3 * k - 1) * (k - 1) = 0 := by
  simp only [S, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2 * h

/-- (1) P の座標は (1, -2, -1)。 -/
theorem part1 (P : Space) : IsP P ↔ P = !₂[1, -2, -1] := by
  constructor
  · rintro ⟨hS, hperp, hy⟩
    obtain ⟨k, rfl⟩ := (perp_iff P).1 hperp
    rw [smul_mem_S_iff] at hS
    -- y 座標の条件 -2k ≤ -1 より k ≥ 1/2 なので，k = 1/3 は不適で k = 1
    have hk : 1 / 2 ≤ k := by
      simp at hy
      linarith
    obtain rfl : k = 1 := by
      rcases mul_eq_zero.1 hS with h | h
      · linarith
      · linarith
    simp
  · rintro rfl
    refine ⟨?_, (perp_iff _).2 ⟨1, by simp⟩, by simp⟩
    simp [S]
    norm_num

/-- 条件をみたす点 P が存在する（(1) より P(1, -2, -1)）。 -/
theorem exists_isP : ∃ P, IsP P := ⟨_, (part1 _).2 rfl⟩

/-- P から α に下ろした垂線と α の交点 H が存在する。 -/
theorem exists_isH (P : Space) : ∃ H, IsH P H := by
  -- P の α への正射影をとる
  have : Nonempty α := ⟨⟨A, mem_affineSpan ℝ (Set.mem_insert A _)⟩⟩
  exact ⟨EuclideanGeometry.orthogonalProjection α P,
    EuclideanGeometry.orthogonalProjection_mem_orthogonal α P,
    EuclideanGeometry.orthogonalProjection_mem P⟩

/-! ### (2) -/

/-- 点 X が α 上にあることは，実数 s，t を用いて AX→ = s AB→ + t AC→ と表せることと同値。 -/
theorem mem_α_iff (X : Space) :
    X ∈ α ↔ ∃ s t : ℝ, X -ᵥ A = s • (B -ᵥ A) + t • (C -ᵥ A) := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem
    (show A ∈ α from mem_affineSpan ℝ (Set.mem_insert A _)) X, direction_α, Submodule.mem_span_pair]
  simp only [eq_comm]

/-- P(1, -2, -1) のとき，PH→ = PA→ + s AB→ + t AC→ について
PH→ · AB→ = PA→ · AB→ + s |AB→|² + t AB→ · AC→ = 1 + 3s + 3t。 -/
theorem inner_AB_PH (s t : ℝ) :
    inner ℝ (B -ᵥ A) ((A -ᵥ !₂[1, -2, -1]) + s • (B -ᵥ A) + t • (C -ᵥ A)) =
      1 + 3 * s + 3 * t := by
  simp [A, B, C, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  ring

/-- P(1, -2, -1) のとき，PH→ = PA→ + s AB→ + t AC→ について
PH→ · AC→ = PA→ · AC→ + s AB→ · AC→ + t |AC→|² = 5 + 3s + 11t。 -/
theorem inner_AC_PH (s t : ℝ) :
    inner ℝ (C -ᵥ A) ((A -ᵥ !₂[1, -2, -1]) + s • (B -ᵥ A) + t • (C -ᵥ A)) =
      5 + 3 * s + 11 * t := by
  simp [A, B, C, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
  ring

/-- P(1, -2, -1) のとき，AH→ = (1/6) AB→ - (1/2) AC→：AH→ = s AB→ + t AC→ とおくと，PH→ が
AB→，AC→ の両方に垂直であることから 1 + 3s + 3t = 0，5 + 3s + 11t = 0 となり，これを解く。 -/
theorem vsub_A_of_isH {H : Space} (hH : IsH !₂[1, -2, -1] H) :
    H -ᵥ A = (1 / 6 : ℝ) • (B -ᵥ A) + (-1 / 2 : ℝ) • (C -ᵥ A) := by
  obtain ⟨s, t, hst⟩ := (mem_α_iff H).1 hH.2
  have hPH := (mem_orthogonal_direction_iff_inner _).1 (AffineSubspace.mem_mk'.1 hH.1)
  rw [← vsub_add_vsub_cancel H A (!₂[1, -2, -1] : Space), add_comm, hst, ← add_assoc,
    inner_AB_PH, inner_AC_PH] at hPH
  obtain rfl : t = -1 / 2 := by linarith [hPH.1, hPH.2]
  obtain rfl : s = 1 / 6 := by linarith [hPH.1, hPH.2]
  exact hst

/-- AB→，AC→ は1次独立：s AB→ + t AC→ = s' AB→ + t' AC→ ならば s = s'，t = t'。 -/
theorem coeff_eq {s t s' t' : ℝ}
    (h : s • (B -ᵥ A) + t • (C -ᵥ A) = s' • (B -ᵥ A) + t' • (C -ᵥ A)) : s = s' ∧ t = t' := by
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp [A, B, C] at h1 h2
  constructor <;> linarith

/-- (2) OH→ = OA→ + s AB→ + t AC→ をみたす実数 s，t は s = 1/6，t = -1/2。 -/
theorem part2 {P H : Space} (hP : IsP P) (hH : IsH P H) (s t : ℝ) :
    H -ᵥ O = (A -ᵥ O) + s • (B -ᵥ A) + t • (C -ᵥ A) ↔ s = 1 / 6 ∧ t = -1 / 2 := by
  rw [(part1 P).1 hP] at hH
  -- OH→ = OA→ + s AB→ + t AC→ は AH→ = s AB→ + t AC→ と同値
  rw [← vsub_add_vsub_cancel H A O, add_assoc, add_comm (H -ᵥ A), add_right_inj,
    vsub_A_of_isH hH]
  constructor
  · intro h
    obtain ⟨hs, ht⟩ := coeff_eq h
    exact ⟨hs.symm, ht.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### (3) -/

/-- A，B，C は一直線上にない：AB→ = (1, 1, -1)，AC→ = (3, 1, 1) は平行でない。 -/
theorem affineIndependent_ABC : AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (Set.mem_insert A _)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv B (by simp)
  obtain ⟨q, hq⟩ := hv C (by simp)
  have hr0 : r * v 0 = 1 := by
    have := congrArg (· 0) hr
    simp [A, B] at this
    linarith
  have hr1 : r * v 1 = 1 := by
    have := congrArg (· 1) hr
    simp [A, B] at this
    linarith
  have hq0 : q * v 0 = 3 := by
    have := congrArg (· 0) hq
    simp [A, C] at this
    linarith
  have hq1 : q * v 1 = 1 := by
    have := congrArg (· 1) hq
    simp [A, C] at this
    linarith
  -- r v→ = AB→ = (1, 1, -1)，q v→ = AC→ = (3, 1, 1) の x，y 成分から q = 3r かつ q = r
  have e₀ : q * (r * v 0) = r * (q * v 0) := by ring
  have e₁ : q * (r * v 1) = r * (q * v 1) := by ring
  rw [hr0, hq0] at e₀
  rw [hr1, hq1] at e₁
  have hr : r = 0 := by linarith
  rw [hr, zero_mul] at hr0
  exact zero_ne_one hr0

/-- △ABC の面積は (1/2)√(|AB→|²|AC→|² - (AB→ · AC→)²) = (1/2)√(3·11 - 3²) = √6。 -/
theorem area_ABC :
    1 / 2 * √(‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - inner ℝ (B -ᵥ A) (C -ᵥ A) ^ 2) = √6 := by
  have hB : ‖B -ᵥ A‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [A, B, Fin.sum_univ_three]
    norm_num
  have hC : ‖C -ᵥ A‖ ^ 2 = 11 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [A, C, Fin.sum_univ_three]
    norm_num
  have hBC : inner ℝ (B -ᵥ A) (C -ᵥ A) = 3 := by
    simp [A, B, C, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]
    norm_num
  rw [hB, hC, hBC, show (3 * 11 - 3 ^ 2 : ℝ) = 2 ^ 2 * 6 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- P と α の距離は垂線の長さ PH：α 上の点 X について，PH→ ⟂ HX→ より PX² = PH² + HX² ≥ PH²。 -/
theorem infDist_α_eq_dist {P H : Space} (hH : IsH P H) : Metric.infDist P α = dist P H := by
  have hPH : P -ᵥ H ∈ α.directionᗮ := by
    rw [← neg_vsub_eq_vsub_rev]
    exact Submodule.neg_mem _ (AffineSubspace.mem_mk'.1 hH.1)
  refine le_antisymm (Metric.infDist_le_dist_of_mem hH.2)
    ((Metric.le_infDist ⟨H, hH.2⟩).2 fun X hX ↦ ?_)
  have horth : inner ℝ (P - H) (X - H) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (AffineSubspace.vsub_mem_direction hX hH.2) hPH
  rw [dist_eq_norm, dist_eq_norm, show P - X = (P - H) - (X - H) by abel]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sub_sq_real (P - H), horth]
  nlinarith [sq_nonneg ‖X - H‖]

/-- P(1, -2, -1) のとき，H = A + (1/6)AB→ - (1/2)AC→ = (-1/3, 2/3, 1/3) で PH→ = -(4/3)n→
（n→ = (1, -2, -1)）なので，PH = (4/3)|n→| = 4√6/3。 -/
theorem dist_PH {H : Space} (hH : IsH !₂[1, -2, -1] H) : dist !₂[1, -2, -1] H = 4 * √6 / 3 := by
  have hAH := vsub_A_of_isH hH
  have hH' : H = !₂[-1 / 3, 2 / 3, 1 / 3] := by
    ext i
    have := congrArg (· i) hAH
    fin_cases i <;> simp [A, B, C] at this ⊢ <;> linarith
  have hPH : (!₂[1, -2, -1] : Space) - H = (4 / 3 : ℝ) • !₂[1, -2, -1] := by
    rw [hH']
    ext i
    fin_cases i <;> simp <;> norm_num
  have hn : ‖(!₂[1, -2, -1] : Space)‖ = √6 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
    norm_num
  rw [dist_eq_norm, hPH, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  ring

/-- (3) 四面体 ABCP（4 点 A，B，C，P の凸包）の体積は 8/3：底面 △ABC の面積 √6，高さ PH = 4√6/3
（H は P から α に下ろした垂線と α の交点）として (1/3)·√6·(4√6/3) = 8/3。 -/
theorem part3 {P : Space} (hP : IsP P) :
    (volume (convexHull ℝ ({A, B, C, P} : Set Space))).toReal = 8 / 3 := by
  obtain ⟨H, hH⟩ := exists_isH P
  rw [(part1 P).1 hP] at hH ⊢
  rw [NyushiMath.volume_tetrahedron_base_height A B C _ affineIndependent_ABC]
  change 1 / 3 * (1 / 2 * √(‖B -ᵥ A‖ ^ 2 * ‖C -ᵥ A‖ ^ 2 - inner ℝ (B -ᵥ A) (C -ᵥ A) ^ 2)) *
    Metric.infDist _ (α : Set Space) = 8 / 3
  rw [area_ABC, infDist_α_eq_dist hH, dist_PH hH]
  linear_combination (4 / 9 : ℝ) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 6 by norm_num)

/-! ### 別解 -/

namespace Alt.PlaneEquation

/-- 平面 α の方程式は x - 2y - z + 2 = 0。 -/
theorem mem_α_iff_eq (X : Space) : X ∈ α ↔ X 0 - 2 * X 1 - X 2 + 2 = 0 := by
  rw [mem_α_iff]
  constructor
  · rintro ⟨s, t, h⟩
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp [A, B, C] at h0 h1 h2
    linarith
  · intro h
    refine ⟨(X 1 - X 2) / 2, (X 1 + X 2 - 2) / 2, ?_⟩
    ext i
    fin_cases i <;> simp [A, B, C] <;> linarith

/-- P(1, -2, -1) から α に下ろした垂線は直線 OP：垂線上の点は，実数 m を用いて m(1, -2, -1) と
表される点である。 -/
theorem mem_perpLine_iff (H : Space) :
    H ∈ perpLine !₂[1, -2, -1] ↔ ∃ m : ℝ, H = m • !₂[1, -2, -1] := by
  rw [perpLine, AffineSubspace.mem_mk', mem_orthogonal_direction_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [add_smul, one_smul, ← hk, vsub_eq_sub, sub_add_cancel]⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m - 1, by rw [sub_smul, one_smul, vsub_eq_sub]⟩

/-- P(1, -2, -1) のとき，H の座標は (-1/3, 2/3, 1/3)：H(m, -2m, -m) を α の方程式に代入して
6m + 2 = 0。 -/
theorem eq_of_isH {H : Space} (hH : IsH !₂[1, -2, -1] H) : H = !₂[-1 / 3, 2 / 3, 1 / 3] := by
  obtain ⟨m, rfl⟩ := (mem_perpLine_iff H).1 hH.1
  have h := (mem_α_iff_eq _).1 hH.2
  simp at h
  obtain rfl : m = -1 / 3 := by linarith
  ext i
  fin_cases i <;> simp <;> norm_num

/-- (2) 別解（平面の方程式）：OH→ = OA→ + s AB→ + t AC→ をみたす実数 s，t は s = 1/6，t = -1/2。 -/
theorem part2 {P H : Space} (hP : IsP P) (hH : IsH P H) (s t : ℝ) :
    H -ᵥ O = (A -ᵥ O) + s • (B -ᵥ A) + t • (C -ᵥ A) ↔ s = 1 / 6 ∧ t = -1 / 2 := by
  rw [(part1 P).1 hP] at hH
  rw [eq_of_isH hH]
  constructor
  · intro h
    -- AH→ = (-4/3, -1/3, -2/3) = (s + 3t, s + t, -s + t) の y，z 成分を比べる
    have h1 := congrArg (· 1) h
    have h2 := congrArg (· 2) h
    simp [O, A, B, C] at h1 h2
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> simp [O, A, B, C] <;> norm_num

end Alt.PlaneEquation

namespace Alt.Determinant

/-- (3) 別解（行列式）：四面体 ABCP の体積は，四面体の体積公式 (1/6)|det(AB→, AC→, AP→)| で
AB→ = (1, 1, -1)，AC→ = (3, 1, 1)，AP→ = (0, -3, -2) より det = 16 なので 8/3。 -/
theorem part3 {P : Space} (hP : IsP P) :
    (volume (convexHull ℝ ({A, B, C, P} : Set Space))).toReal = 8 / 3 := by
  rw [(part1 P).1 hP, NyushiMath.volume_tetrahedron, Matrix.det_fin_three]
  simp [A, B, C]
  norm_num

end Alt.Determinant

end NyushiMath.Kyushu.Y2026.Humanities.Problem02
