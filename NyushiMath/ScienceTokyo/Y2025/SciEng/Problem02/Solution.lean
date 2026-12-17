module

public import Mathlib
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.VolumeRatio

/-!
# 東京科学大学 2025年度入試 理工学系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/SciEng/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.SciEng.Problem02

open MeasureTheory

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 直線 ℓ：点 (0, 0, 1) を通り (1, -1, 0) を方向ベクトルとする直線。 -/
noncomputable def ℓ : AffineSubspace ℝ Space := AffineSubspace.mk' !₂[0, 0, 1] (ℝ ∙ !₂[1, -1, 0])

/-- 直線 m：点 (1, 0, 3) を通り (0, 1, -2) を方向ベクトルとする直線。 -/
noncomputable def m : AffineSubspace ℝ Space := AffineSubspace.mk' !₂[1, 0, 3] (ℝ ∙ !₂[0, 1, -2])

/-- (1) の条件：P は ℓ 上の点，Q は m 上の点で，直線 PQ は直線 ℓ と直線 m に垂直。 -/
def Cond (P Q : Space) : Prop :=
  P ∈ ℓ ∧ Q ∈ m ∧ line[ℝ, P, Q].direction ⟂ ℓ.direction ∧ line[ℝ, P, Q].direction ⟂ m.direction

/-- 点 A = (t, -t, 1)。 -/
def A (t : ℝ) : Space := !₂[t, -t, 1]

/-- 点 B = (2 + t + sin t, -2 - t - sin t, 1)。 -/
noncomputable def B (t : ℝ) : Space := !₂[2 + t + Real.sin t, -2 - t - Real.sin t, 1]

/-- 点 C = (1, t, 3 - 2t)。 -/
def C (t : ℝ) : Space := !₂[1, t, 3 - 2 * t]

/-- 点 D = (1, 2 + t + cos t, -1 - 2t - 2cos t)。 -/
noncomputable def D (t : ℝ) : Space := !₂[1, 2 + t + Real.cos t, -1 - 2 * t - 2 * Real.cos t]

/-- 四面体 ABCD（4点 A, B, C, D の凸包）の体積 V(t)。 -/
noncomputable def V (t : ℝ) : ℝ :=
  (volume (convexHull ℝ ({A t, B t, C t, D t} : Set Space))).toReal


/-! ### (1) -/

/-- ℓ 上の点は，実数 s を用いて (s, -s, 1) と表せる点である。 -/
theorem mem_ℓ_iff (P : Space) : P ∈ ℓ ↔ ∃ s : ℝ, P = !₂[s, -s, 1] := by
  rw [ℓ, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    ext i
    have := congrArg (· i) hs
    fin_cases i <;> simp at this ⊢ <;> linarith
  · rintro ⟨s, rfl⟩
    refine ⟨s, ?_⟩
    ext i
    fin_cases i <;> simp

/-- m 上の点は，実数 r を用いて (1, r, 3 - 2r) と表せる点である。 -/
theorem mem_m_iff (Q : Space) : Q ∈ m ↔ ∃ r : ℝ, Q = !₂[1, r, 3 - 2 * r] := by
  rw [m, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_⟩
    ext i
    have := congrArg (· i) hr
    fin_cases i <;> simp at this ⊢ <;> linarith
  · rintro ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    ext i
    fin_cases i <;> simp
    ring

/-- 直線 PQ が方向ベクトル v の直線と垂直であることは，PQ→ · v = 0 と同値。 -/
theorem perp_iff (P Q v : Space) :
    line[ℝ, P, Q].direction ⟂ (ℝ ∙ v) ↔
      (Q 0 - P 0) * v 0 + (Q 1 - P 1) * v 1 + (Q 2 - P 2) * v 2 = 0 := by
  rw [direction_affineSpan, vectorSpan_pair, Submodule.isOrtho_span]
  simp only [vsub_eq_sub, Set.mem_singleton_iff, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Pi.star_apply, star_trivial, Fin.sum_univ_three, Fin.isValue, forall_eq,
    PiLp.sub_apply]
  constructor <;> intro h <;> linarith

/-- P(s, -s, 1)，Q(1, r, 3 - 2r) のとき，PQ ⊥ ℓ は 2s + r = 1 と同値。 -/
theorem perp_ℓ_iff (s r : ℝ) :
    line[ℝ, !₂[s, -s, 1], !₂[1, r, 3 - 2 * r]].direction ⟂ ℓ.direction ↔ 2 * s + r = 1 := by
  rw [ℓ, AffineSubspace.direction_mk', perp_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, sub_neg_eq_add,
    mul_neg, neg_add_rev, Matrix.cons_val, mul_zero, add_zero]
  constructor <;> intro h <;> linarith

/-- P(s, -s, 1)，Q(1, r, 3 - 2r) のとき，PQ ⊥ m は s + 5r = 4 と同値。 -/
theorem perp_m_iff (s r : ℝ) :
    line[ℝ, !₂[s, -s, 1], !₂[1, r, 3 - 2 * r]].direction ⟂ m.direction ↔ s + 5 * r = 4 := by
  rw [m, AffineSubspace.direction_mk', perp_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, sub_neg_eq_add,
    mul_one, zero_add, Matrix.cons_val, mul_neg]
  constructor <;> intro h <;> linarith

/-- 条件は，P(s, -s, 1)，Q(1, r, 3 - 2r) で 2s + r = 1，s + 5r = 4 となることと同値。 -/
theorem cond_iff (P Q : Space) :
    Cond P Q ↔ ∃ s r : ℝ, P = !₂[s, -s, 1] ∧ Q = !₂[1, r, 3 - 2 * r] ∧
      2 * s + r = 1 ∧ s + 5 * r = 4 := by
  constructor
  · rintro ⟨hP, hQ, hℓ, hm⟩
    obtain ⟨s, rfl⟩ := (mem_ℓ_iff P).1 hP
    obtain ⟨r, rfl⟩ := (mem_m_iff Q).1 hQ
    exact ⟨s, r, rfl, rfl, (perp_ℓ_iff s r).1 hℓ, (perp_m_iff s r).1 hm⟩
  · rintro ⟨s, r, rfl, rfl, h₁, h₂⟩
    exact ⟨(mem_ℓ_iff _).2 ⟨s, rfl⟩, (mem_m_iff _).2 ⟨r, rfl⟩, (perp_ℓ_iff s r).2 h₁,
      (perp_m_iff s r).2 h₂⟩

/-- 条件を満たす P, Q は P(1/9, -1/9, 1)，Q(1, 7/9, 13/9) に限る。 -/
theorem cond_iff_eq (P Q : Space) :
    Cond P Q ↔ P = !₂[1 / 9, -1 / 9, 1] ∧ Q = !₂[1, 7 / 9, 13 / 9] := by
  rw [cond_iff]
  constructor
  · rintro ⟨s, r, rfl, rfl, h₁, h₂⟩
    obtain rfl : s = 1 / 9 := by linarith
    obtain rfl : r = 7 / 9 := by linarith
    norm_num
  · rintro ⟨rfl, rfl⟩
    exact ⟨1 / 9, 7 / 9, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- PQ = √((8/9)² + (8/9)² + (4/9)²) = 4/3。 -/
theorem dist_P_Q : dist (!₂[1 / 9, -1 / 9, 1] : Space) !₂[1, 7 / 9, 13 / 9] = 4 / 3 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  simp
  norm_num

/-- (1) P(1/9, -1/9, 1)，Q(1, 7/9, 13/9) で，PQ = 4/3。 -/
theorem part1 :
    (∀ P Q, Cond P Q ↔ P = !₂[1 / 9, -1 / 9, 1] ∧ Q = !₂[1, 7 / 9, 13 / 9]) ∧
      ∀ P Q, Cond P Q → dist P Q = 4 / 3 := by
  refine ⟨cond_iff_eq, fun P Q h ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := (cond_iff_eq P Q).1 h
  exact dist_P_Q

/-! ### (2) -/

/-- 四面体の体積公式より V(t) = (2/3)(2 + sin t)(2 + cos t)。 -/
theorem V_eq (t : ℝ) : V t = 2 / 3 * ((2 + Real.sin t) * (2 + Real.cos t)) := by
  rw [V, NyushiMath.volume_tetrahedron, Matrix.det_fin_three]
  simp only [Fin.isValue, B, Matrix.cons_val_zero, A, Matrix.cons_val_one, sub_neg_eq_add,
    Matrix.cons_val, sub_self, C, D, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    zero_mul, add_zero, sub_zero]
  have h1 : 0 ≤ 2 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  have h2 : 0 ≤ 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  rw [abs_of_nonpos (by nlinarith [mul_nonneg h1 h2])]
  ring

/-- (2) V(0) = 4。 -/
theorem part2 : V 0 = 4 := by
  rw [V_eq]
  norm_num

/-! ### (3) -/

/-- u = sin t + cos t とおくと V(t) = ((u + 2)² + 3)/3。 -/
theorem V_eq_sq (t : ℝ) : V t = ((Real.sin t + Real.cos t + 2) ^ 2 + 3) / 3 := by
  rw [V_eq]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- -√2 ≤ sin t + cos t ≤ √2。 -/
theorem sin_add_cos_mem (t : ℝ) : Real.sin t + Real.cos t ∈ Set.Icc (-√2) √2 := by
  have h : (Real.sin t + Real.cos t) ^ 2 ≤ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t - Real.cos t)]
  exact abs_le.1 (Real.abs_le_sqrt h)

/-- t = π/4 のとき sin t + cos t = √2 で，V(π/4) = (9 + 4√2)/3。 -/
theorem V_pi_div_four : V (Real.pi / 4) = (9 + 4 * √2) / 3 := by
  rw [V_eq_sq, Real.sin_pi_div_four, Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- t = 5π/4 のとき sin t + cos t = -√2 で，V(5π/4) = (9 - 4√2)/3。 -/
theorem V_five_pi_div_four : V (5 * Real.pi / 4) = (9 - 4 * √2) / 3 := by
  rw [V_eq_sq, show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
    Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- (3) t ≥ 0 における V(t) の最大値は (9 + 4√2)/3，最小値は (9 - 4√2)/3。 -/
theorem part3 :
    IsGreatest (V '' Set.Ici 0) ((9 + 4 * √2) / 3) ∧
      IsLeast (V '' Set.Ici 0) ((9 - 4 * √2) / 3) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlt : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨⟨⟨Real.pi / 4, by simp only [Set.mem_Ici]; positivity, V_pi_div_four⟩, ?_⟩,
    ⟨⟨5 * Real.pi / 4, by simp only [Set.mem_Ici]; positivity, V_five_pi_div_four⟩, ?_⟩⟩
  · rintro _ ⟨t, -, rfl⟩
    obtain ⟨h₁, h₂⟩ := sin_add_cos_mem t
    rw [V_eq_sq]
    nlinarith
  · rintro _ ⟨t, -, rfl⟩
    obtain ⟨h₁, h₂⟩ := sin_add_cos_mem t
    rw [V_eq_sq]
    nlinarith

namespace Alt.VolumeRatio

/-! ### 別解：(1) の PQ を使い，△PCD を底面とする四面体 BPCD との体積比で求める -/

open RealInnerProductSpace

/-- PQ が直線 CD に垂直（Q は直線 CD 上）のとき，底辺 CD，高さ PQ とみて △PCD = (1/2)CD · PQ。
左辺は △PCD の面積 (1/2)√(|PC→|²|PD→|² - (PC→ · PD→)²)。 -/
theorem area_PCD {P Q C D : Space} (hQ : Q ∈ line[ℝ, C, D]) (hPQ : ⟪P - Q, D - C⟫ = 0) :
    1 / 2 * √(‖C -ᵥ P‖ ^ 2 * ‖D -ᵥ P‖ ^ 2 - ⟪C -ᵥ P, D -ᵥ P⟫ ^ 2) =
      1 / 2 * (dist C D * dist P Q) := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hQ
  rw [dist_comm C D, dist_eq_norm, dist_eq_norm]
  set q : Space := AffineMap.lineMap C D r with hq
  -- QC→ = -r CD→，QD→ = (1 - r) CD→。
  have hC : C -ᵥ P = -(P - q) - r • (D - C) := by
    rw [hq, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add]; module
  have hD : D -ᵥ P = -(P - q) + (1 - r) • (D - C) := by
    rw [hq, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add]; module
  have hPQ' : ⟪D - C, P - q⟫ = 0 := by rw [real_inner_comm]; exact hPQ
  have key : ‖C -ᵥ P‖ ^ 2 * ‖D -ᵥ P‖ ^ 2 - ⟪C -ᵥ P, D -ᵥ P⟫ ^ 2 =
      (‖D - C‖ * ‖P - q‖) ^ 2 := by
    rw [hC, hD, mul_pow]
    generalize P - q = p at hPQ hPQ' ⊢
    generalize D - C = u at hPQ hPQ' ⊢
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, hPQ, hPQ']
    ring
  rw [key, Real.sqrt_sq (by positivity)]

/-- CD→ = (2 + cos t)(0, 1, -2)。 -/
theorem D_sub_C (t : ℝ) : D t - C t = (2 + Real.cos t) • (!₂[0, 1, -2] : Space) := by
  ext i
  fin_cases i <;> simp [C, D] <;> ring

/-- 0 < 2 + cos t。 -/
theorem two_add_cos_pos (t : ℝ) : 0 < 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]

/-- AB = √2(2 + sin t)。 -/
theorem dist_A_B (t : ℝ) : dist (A t) (B t) = √2 * (2 + Real.sin t) := by
  have h : 0 ≤ 2 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, ← Real.sqrt_sq h, ← Real.sqrt_mul (by norm_num)]
  simp only [Real.dist_eq, sq_abs]
  congr 1
  simp [A, B]
  ring

/-- CD = √5(2 + cos t)。 -/
theorem dist_C_D (t : ℝ) : dist (C t) (D t) = √5 * (2 + Real.cos t) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, ← Real.sqrt_sq (two_add_cos_pos t).le,
    ← Real.sqrt_mul (by norm_num)]
  simp only [Real.dist_eq, sq_abs]
  congr 1
  simp [C, D]
  ring

/-- t ≥ 0 のとき，B の x 座標 2 + t + sin t は P の x 座標 1/9 より大きい
（t ≥ 0 では B は P に一致せず，P からみて一方の側にある）。 -/
theorem B_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 2 + t + Real.sin t - 1 / 9 := by
  linarith [Real.neg_one_le_sin t]

/-- t ≥ 0 のとき，PB = √2(2 + t + sin t - 1/9)。 -/
theorem dist_P_B {t : ℝ} (ht : 0 ≤ t) :
    dist (!₂[1 / 9, -1 / 9, 1] : Space) (B t) = √2 * (2 + t + Real.sin t - 1 / 9) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, ← Real.sqrt_sq (B_pos ht).le,
    ← Real.sqrt_mul (by norm_num)]
  simp only [Real.dist_eq, sq_abs]
  congr 1
  simp [B]
  ring

/-- Q は直線 CD（= m）上にある。 -/
theorem Q_mem (t : ℝ) : (!₂[1, 7 / 9, 13 / 9] : Space) ∈ line[ℝ, C t, D t] := by
  have h := (two_add_cos_pos t).ne'
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨(7 / 9 - t) / (2 + Real.cos t), ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, D_sub_C, smul_smul, div_mul_cancel₀ _ h]
  ext i
  fin_cases i <;> simp [C]
  ring

/-- P は直線 CD 上になく，P, C, D は一直線上にない。 -/
theorem affineIndependent_PCD (t : ℝ) :
    AffineIndependent ℝ ![(!₂[1 / 9, -1 / 9, 1] : Space), C t, D t] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  have hne : C t ≠ D t := by
    rw [← dist_pos, dist_C_D]
    have := two_add_cos_pos t
    positivity
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1
    (hcol.mem_affineSpan_of_mem_of_ne (p₃ := !₂[1 / 9, -1 / 9, 1]) (by simp) (by simp) (by simp)
      hne)
  -- 直線 CD 上の点の x 座標は 1。
  have := congrArg (· 0) hr
  rw [AffineMap.lineMap_apply, vsub_eq_sub, D_sub_C] at this
  simp [C] at this

/-- B から平面 PCD に下ろした垂線の足 H は，P を通り m に平行な直線上にあり，直角三角形 BPH で
∠BPH は ℓ と m のなす角 θ（cos θ = 1/√10）。よって B と平面 PCD の距離は
BH = PB sin θ = (3/√10)PB。 -/
theorem infDist_B {t : ℝ} (ht : 0 ≤ t) :
    Metric.infDist (B t) (affineSpan ℝ {(!₂[1 / 9, -1 / 9, 1] : Space), C t, D t}) =
      3 / √10 * dist (!₂[1 / 9, -1 / 9, 1] : Space) (B t) := by
  have hc := B_pos ht
  set c := 2 + t + Real.sin t - 1 / 9 with hcdef
  have hcos := (two_add_cos_pos t).ne'
  -- 垂線の足 H = P - (c/5)(0, 1, -2)（c = 2 + t + sin t - 1/9）。
  have hH : (!₂[1 / 9, -1 / 9 - c / 5, 1 + 2 * c / 5] : Space) ∈
      affineSpan ℝ {(!₂[1 / 9, -1 / 9, 1] : Space), C t, D t} := by
    have h := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _
      (-(c / 5) / (2 + Real.cos t)) (AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ {(!₂[1 / 9, -1 / 9, 1] : Space), C t, D t}
          (show D t ∈ _ by simp)) (subset_affineSpan ℝ _ (show C t ∈ _ by simp))))
      (subset_affineSpan ℝ _ (show (!₂[1 / 9, -1 / 9, 1] : Space) ∈ _ by simp))
    rw [vsub_eq_sub, D_sub_C, smul_smul, div_mul_cancel₀ _ hcos] at h
    convert h using 1
    ext i
    fin_cases i <;> simp <;> ring
  -- BH→ は PC→, PD→ に垂直。
  have hperp : B t - !₂[1 / 9, -1 / 9 - c / 5, 1 + 2 * c / 5] ∈
      (affineSpan ℝ {(!₂[1 / 9, -1 / 9, 1] : Space), C t, D t}).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ
      (show (!₂[1 / 9, -1 / 9, 1] : Space) ∈ _ from Set.mem_insert _ _), Submodule.mem_orthogonal]
    intro u hu
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_left]
    refine Submodule.span_le.2 ?_ hu
    rintro _ ⟨x, rfl | rfl | rfl, rfl⟩ <;>
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left] <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, B, C, D,
        hcdef] <;> ring
  -- BH² = c²(1 + 16/25 + 4/25) = (9/5)c²，PB² = 2c²。
  rw [NyushiMath.infDist_affineSubspace_eq_dist hH hperp, dist_P_B ht, ← hcdef,
    EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity),
    Fin.sum_univ_three]
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h10 := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have e : 3 / √10 * (√2 * c) * (3 / √10 * (√2 * c)) = 9 / √10 ^ 2 * (√2 ^ 2 * c ^ 2) := by ring
  rw [e, h2, h10]
  simp only [Real.dist_eq, sq_abs]
  simp [B, hcdef]
  ring

/-- △PCD を底面とみて，四面体 BPCD の体積は
(1/3) · (1/2)CD · PQ · PB sin θ（PQ = 4/3，sin θ = 3/√10）。 -/
theorem volume_BPCD {t : ℝ} (ht : 0 ≤ t) :
    (volume (convexHull ℝ {(!₂[1 / 9, -1 / 9, 1] : Space), C t, D t, B t})).toReal =
      1 / 3 * (1 / 2 * (dist (C t) (D t) * (4 / 3))) *
        (3 / √10 * dist (!₂[1 / 9, -1 / 9, 1] : Space) (B t)) := by
  rw [NyushiMath.volume_tetrahedron_base_height _ _ _ _ (affineIndependent_PCD t),
    area_PCD (Q_mem t), dist_P_Q, infDist_B ht]
  -- PQ ⊥ CD
  rw [D_sub_C, real_inner_smul_right]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  norm_num

/-- A, P, B は直線 ℓ 上にあるので，平面 BCD を底面とみて，四面体 ABCD と四面体 PBCD の体積比は
AB : PB。t ≥ 0 では B ≠ P なので，P が線分 AB 上にあるかどうかによらない。 -/
theorem V_eq_ratio {t : ℝ} (ht : 0 ≤ t) :
    V t = dist (A t) (B t) / dist (!₂[1 / 9, -1 / 9, 1] : Space) (B t) *
      (volume (convexHull ℝ {(!₂[1 / 9, -1 / 9, 1] : Space), C t, D t, B t})).toReal := by
  have hs : 0 ≤ 2 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  have hb := B_pos ht
  have hset : ({!₂[1 / 9, -1 / 9, 1], C t, D t, B t} : Set Space) =
      {!₂[1 / 9, -1 / 9, 1], B t, C t, D t} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hk : A t - B t = ((2 + Real.sin t) / (2 + t + Real.sin t - 1 / 9)) •
      ((!₂[1 / 9, -1 / 9, 1] : Space) - B t) := by
    have : (!₂[1 / 9, -1 / 9, 1] : Space) - B t =
        (2 + t + Real.sin t - 1 / 9) • (!₂[-1, 1, 0] : Space) := by
      ext i
      fin_cases i <;> simp [B]
      ring
    rw [this, smul_smul, div_mul_cancel₀ _ hb.ne']
    ext i
    fin_cases i <;> simp [A, B] <;> ring
  rw [V, hset, NyushiMath.volume_tetrahedron_of_sub_eq_smul_fin_three
    (subset_affineSpan ℝ _ (by simp)) hk, abs_of_nonneg (by positivity), dist_A_B, dist_P_B ht,
    mul_div_mul_left _ _ (by positivity)]

/-- V(t) = (1/6)AB · CD · PQ · sin θ（PQ = 4/3，sin θ = 3/√10）で，AB = √2(2 + sin t)，
CD = √5(2 + cos t) なので，t ≥ 0 のとき V(t) = (2/3)(2 + sin t)(2 + cos t)。 -/
theorem V_eq {t : ℝ} (ht : 0 ≤ t) : V t = 2 / 3 * ((2 + Real.sin t) * (2 + Real.cos t)) := by
  have hPB : dist (!₂[1 / 9, -1 / 9, 1] : Space) (B t) ≠ 0 := by
    rw [dist_P_B ht]
    have := B_pos ht
    positivity
  have h10 : √10 = √2 * √5 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h : V t = 1 / 6 * dist (A t) (B t) * dist (C t) (D t) * (4 / 3) * (3 / √10) := by
    rw [V_eq_ratio ht, volume_BPCD ht]
    generalize dist (!₂[1 / 9, -1 / 9, 1] : Space) (B t) = p at hPB ⊢
    field_simp
    ring
  rw [h, dist_A_B, dist_C_D, h10]
  field_simp
  ring

/-- (2) 別解（体積比）：V(0) = 4。 -/
theorem part2 : V 0 = 4 := by
  rw [V_eq le_rfl]
  norm_num

/-- u = sin t + cos t とおくと，t ≥ 0 のとき V(t) = ((u + 2)² + 3)/3。 -/
theorem V_eq_sq {t : ℝ} (ht : 0 ≤ t) :
    V t = ((Real.sin t + Real.cos t + 2) ^ 2 + 3) / 3 := by
  rw [V_eq ht]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- (3) 別解（体積比）：t ≥ 0 における V(t) の最大値は (9 + 4√2)/3，
最小値は (9 - 4√2)/3。 -/
theorem part3 :
    IsGreatest (V '' Set.Ici 0) ((9 + 4 * √2) / 3) ∧
      IsLeast (V '' Set.Ici 0) ((9 - 4 * √2) / 3) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hlt : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h₀ : 0 ≤ Real.pi / 4 := by positivity
  have h₁ : 0 ≤ Real.pi / 4 + Real.pi := by positivity
  refine ⟨⟨⟨Real.pi / 4, h₀, ?_⟩, ?_⟩, ⟨⟨Real.pi / 4 + Real.pi, h₁, ?_⟩, ?_⟩⟩
  · rw [V_eq_sq h₀, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linarith
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hl, hu⟩ := sin_add_cos_mem t
    rw [V_eq_sq ht]
    nlinarith
  · rw [V_eq_sq h₁, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]
    linarith
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hl, hu⟩ := sin_add_cos_mem t
    rw [V_eq_sq ht]
    nlinarith

end Alt.VolumeRatio

end NyushiMath.ScienceTokyo.Y2025.SciEng.Problem02
