module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Distance
import NyushiMath.Lib.Tetrahedron
import NyushiMath.Lib.Triangle
import NyushiMath.Lib.Vector

/-!
# 京都府立医科大学 2026年度入試 医学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/KyotoPrefMed/Y2026/Medicine/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem03

open EuclideanGeometry MeasureTheory Real

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A，B，C を通る平面 H。 -/
noncomputable def H (A B C : Space) : AffineSubspace ℝ Space := affineSpan ℝ {A, B, C}

/-- 同一直線上にない3点 A，B，C は AC cos∠BAC = BC cos∠ABC を満たす。 -/
def Base (A B C : Space) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ dist A C * cos (∠ B A C) = dist B C * cos (∠ A B C)

/-- P は H 上にない点で，PA = PB = PC を満たす。 -/
def IsP (A B C P : Space) : Prop :=
  P ∉ H A B C ∧ dist P A = dist P B ∧ dist P B = dist P C

/-- Q は点 P から平面 H に下ろした垂線と H の交点：Q は H 上にあり，PQ は H に垂直
（H の方向のすべてのベクトルと直交する）。 -/
def IsFoot (A B C P Q : Space) : Prop :=
  Q ∈ H A B C ∧ ∀ v ∈ (H A B C).direction, inner ℝ (Q - P) v = 0

/-- 問題の設定：3点 A，B，C と点 P，Q。 -/
def Setting (A B C P Q : Space) : Prop := Base A B C ∧ IsP A B C P ∧ IsFoot A B C P Q

/-- (3)(4) の設定：さらに AC = 2，∠APC = ∠ACB を満たす。 -/
def Setting' (A B C P Q : Space) : Prop :=
  Setting A B C P Q ∧ dist A C = 2 ∧ ∠ A P C = ∠ A C B

/-- X は △ABC の外心（3頂点を通る円の中心）：平面 ABC 上にあり，A，B，C から等距離にある。 -/
def IsCircumcenter (A B C X : Space) : Prop :=
  X ∈ H A B C ∧ dist X A = dist X B ∧ dist X B = dist X C

/-- 四面体 PABC（4点 P，A，B，C の凸包）の体積 V。 -/
noncomputable def V (A B C P : Space) : ℝ :=
  (volume (convexHull ℝ ({P, A, B, C} : Set Space))).toReal

/-- (4) の V/PA のとる値の集合。 -/
def ratios : Set ℝ := {r | ∃ A B C P Q, Setting' A B C P Q ∧ V A B C P / dist P A = r}

/-- (4) の対象：V/PA が最大となるときの θ = ∠ABC の値の集合。 -/
def maximizers : Set ℝ :=
  {θ | ∃ A B C P Q, Setting' A B C P Q ∧ ∠ A B C = θ ∧ IsGreatest ratios (V A B C P / dist P A)}

/-- π/4 < θ < π/2 のとき，(3)(4) の設定を満たし ∠ABC = θ となる点 A，B，C，P，Q が存在する。 -/
theorem exists_setting' {θ : ℝ} (hθ : θ ∈ Set.Ioo (π / 4) (π / 2)) :
    ∃ A B C P Q, Setting' A B C P Q ∧ ∠ A B C = θ := by
  -- AB の中点を原点にとり，AB = 4cos θ，AC = BC = 2 の二等辺三角形を xy 平面に置く。
  -- 外心は (0, 2s - 1/s, 0)，P はその真上の高さ h = √(1 - 2c²)/(sc) の点（c = cos θ，s = sin θ）。
  obtain ⟨h₁, h₂⟩ := hθ
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h₂⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
  have hcs := sin_sq_add_cos_sq θ
  have hlt : cos θ < sin θ := by
    rw [← cos_pi_div_two_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  set c := cos θ with hcdef
  set s := sin θ
  have hpos : 0 < 1 - 2 * c ^ 2 := by nlinarith
  set h := √(1 - 2 * c ^ 2) / (s * c) with hh
  have hh0 : 0 < h := div_pos (sqrt_pos.2 hpos) (by positivity)
  have hh2 : h ^ 2 = (1 - 2 * c ^ 2) / (s * c) ^ 2 := by rw [hh, div_pow, sq_sqrt hpos.le]
  -- 頂点と P の距離は 1/c。
  have hR : (2 * c) ^ 2 + (2 * s - 1 / s) ^ 2 + h ^ 2 = (1 / c) ^ 2 := by
    rw [hh2]
    field_simp
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [hs2]
    ring
  have hR' : (1 / s) ^ 2 + h ^ 2 = (1 / c) ^ 2 := by
    rw [← hR]
    field_simp
    linear_combination (-4 * s ^ 2) * hcs
  let A : Space := !₂[-(2 * c), 0, 0]
  let B : Space := !₂[2 * c, 0, 0]
  let C : Space := !₂[0, 2 * s, 0]
  let P : Space := !₂[0, 2 * s - 1 / s, h]
  let Q : Space := !₂[0, 2 * s - 1 / s, 0]
  have hAB : dist A B = 4 * c := by
    rw [NyushiMath.vec_dist_fin_three, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    ring
  have hAC : dist A C = 2 := by
    rw [NyushiMath.vec_dist_fin_three, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    linear_combination 4 * hcs
  have hBC : dist B C = 2 := by
    rw [NyushiMath.vec_dist_fin_three, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    linear_combination 4 * hcs
  have hPA : dist P A = 1 / c := by
    rw [NyushiMath.vec_dist_fin_three, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    linear_combination hR
  have hPB : dist P B = 1 / c := by
    rw [NyushiMath.vec_dist_fin_three, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    linear_combination hR
  have hPC : dist P C = 1 / c := by
    rw [NyushiMath.vec_dist_fin_three, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    linear_combination hR'
  have hAB' : A ≠ B := dist_ne_zero.1 (by rw [hAB]; positivity)
  have hAC' : A ≠ C := dist_ne_zero.1 (by rw [hAC]; positivity)
  have hBC' : B ≠ C := dist_ne_zero.1 (by rw [hBC]; positivity)
  have hPA' : P ≠ A := dist_ne_zero.1 (by rw [hPA]; positivity)
  have hPC' : P ≠ C := dist_ne_zero.1 (by rw [hPC]; positivity)
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_three]
    intro h0
    have h2 : c = 0 ∨ s = 0 := by simpa [A, B, C, cross_apply] using congrFun h0 2
    rcases h2 with h2 | h2
    · linarith
    · exact hs.ne' h2
  -- 平面 ABC は xy 平面。
  have hH : (H A B C : Set Space) = {X | 0 * X 0 + 0 * X 1 + 1 * X 2 + 0 = 0} :=
    NyushiMath.affineSpan_eq_setOf_fin_three (by simp) hind (by simp [A]) (by simp [B])
      (by simp [C])
  have hmem (X : Space) : X ∈ H A B C ↔ X 2 = 0 := by
    rw [← SetLike.mem_coe, hH]
    simp
  have hcosB : cos (∠ A B C) = c := by
    rw [NyushiMath.cos_angle_eq_dist_sq hAB' hBC'.symm, dist_comm B A, hAB, hBC, hAC]
    field_simp
    ring
  refine ⟨A, B, C, P, Q, ⟨⟨⟨hind, ?_⟩, ⟨?_, by rw [hPA, hPB], by rw [hPB, hPC]⟩, ?_, ?_⟩, hAC,
    ?_⟩, ?_⟩
  · rw [NyushiMath.cos_angle_eq_dist_sq hAB'.symm hAC'.symm, hcosB, hAB, hBC, hAC]
    field_simp
    ring
  · rw [hmem]
    simpa [P] using hh0.ne'
  · rw [hmem]
    simp [Q]
  · have hort : Q - P ∈ (H A B C).directionᗮ := by
      rw [H, NyushiMath.mem_orthogonal_direction_affineSpan_iff]
      simp [NyushiMath.inner_eq_fin_three, A, B, C, P, Q]
    exact fun v hv ↦ Submodule.inner_left_of_mem_orthogonal hv hort
  · refine injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ?_
    rw [NyushiMath.cos_angle_eq_dist_sq hPA'.symm hPC'.symm,
      NyushiMath.cos_angle_eq_dist_sq hAC' hBC', hPA, hPC, hAC, dist_comm C A, dist_comm C B, hAC,
      hBC, hAB]
    field_simp
    ring
  · exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hcosB

/-- 問題の設定を満たす点 A，B，C，P，Q が存在する。 -/
theorem exists_setting : ∃ A B C P Q, Setting A B C P Q := by
  obtain ⟨A, B, C, P, Q, h, -⟩ :=
    exists_setting' (θ := π / 3) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact ⟨A, B, C, P, Q, h.1⟩

/-- 同一直線上にない3点 A，B，C は互いに異なる。 -/
theorem Base.ne {A B C : Space} (h : Base A B C) : A ≠ B ∧ A ≠ C ∧ B ≠ C :=
  ⟨by simpa using h.1.injective.ne (show (0 : Fin 3) ≠ 1 by decide),
    by simpa using h.1.injective.ne (show (0 : Fin 3) ≠ 2 by decide),
    by simpa using h.1.injective.ne (show (1 : Fin 3) ≠ 2 by decide)⟩

/-- P は H 上にないから P ≠ A。 -/
theorem ne_PA {A B C P Q : Space} (h : Setting A B C P Q) : P ≠ A := by
  rintro rfl
  exact h.2.1.1 (subset_affineSpan ℝ _ (by simp))

/-- (1) AC = BC。 -/
theorem part1 {A B C P Q : Space} (h : Setting A B C P Q) : dist A C = dist B C := by
  obtain ⟨hAB, hAC, hBC⟩ := h.1.ne
  have hc := dist_pos.2 hAB
  have hb := dist_pos.2 hAC
  have ha := dist_pos.2 hBC
  -- 余弦定理で条件を辺の長さの式に直すと AC² = BC²。
  have h₁ := h.1.2
  rw [NyushiMath.cos_angle_eq_dist_sq hAB.symm hAC.symm,
    NyushiMath.cos_angle_eq_dist_sq hAB hBC.symm, dist_comm B A] at h₁
  field_simp at h₁
  exact (pow_left_inj₀ hb.le ha.le two_ne_zero).1 (by linarith)

/-- H 上の点 X について △PQX は ∠PQX = 90° の直角三角形で，PX² = PQ² + QX²。 -/
theorem dist_sq_eq_add {A B C P Q X : Space} (h : IsFoot A B C P Q) (hX : X ∈ H A B C) :
    dist P X ^ 2 = dist P Q ^ 2 + dist Q X ^ 2 := by
  have h₀ := h.2 _ (AffineSubspace.vsub_mem_direction hX h.1)
  rw [vsub_eq_sub] at h₀
  rw [dist_comm P X, dist_comm P Q, dist_comm Q X, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show X - P = (Q - P) + (X - Q) by abel, norm_add_sq_real, h₀]
  ring

/-- (2) Q は △ABC の外心である。 -/
theorem part2 {A B C P Q : Space} (h : Setting A B C P Q) : IsCircumcenter A B C Q := by
  have hA := dist_sq_eq_add h.2.2 (subset_affineSpan ℝ {A, B, C} (by simp : A ∈ _))
  have hB := dist_sq_eq_add h.2.2 (subset_affineSpan ℝ {A, B, C} (by simp : B ∈ _))
  have hC := dist_sq_eq_add h.2.2 (subset_affineSpan ℝ {A, B, C} (by simp : C ∈ _))
  obtain ⟨-, hPAB, hPBC⟩ := h.2.1
  rw [hPAB] at hA
  rw [← hPBC] at hC
  exact ⟨h.2.2.1, (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith),
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)⟩

/-- 二等辺三角形の底辺の半分：XY = XZ，Y ≠ Z，X ≠ Y のとき XY cos∠XYZ = YZ/2。 -/
theorem dist_mul_cos_eq_half {X Y Z : Space} (h : dist X Y = dist X Z) (hXY : X ≠ Y)
    (hYZ : Y ≠ Z) : dist X Y * cos (∠ X Y Z) = dist Y Z / 2 := by
  have h₁ := dist_pos.2 hXY
  have h₂ := dist_pos.2 hYZ
  rw [NyushiMath.cos_angle_eq_dist_sq hXY hYZ.symm, dist_comm Y X, ← h]
  field_simp
  ring

/-- △ACB と △APC は頂角の等しい二等辺三角形だから，底角も等しい：∠PAC = ∠ABC。 -/
theorem angle_PAC_eq {A B C P Q : Space} (h : Setting' A B C P Q) : ∠ P A C = ∠ A B C := by
  obtain ⟨-, -, hBC⟩ := h.1.1.ne
  have h₁ : ∠ P A C = (π - ∠ A P C) / 2 :=
    NyushiMath.angle_eq_pi_sub_div_two_of_dist_eq (h.1.2.1.2.1.trans h.1.2.1.2.2) (ne_PA h.1).symm
  have h₂ : ∠ C B A = (π - ∠ B C A) / 2 :=
    NyushiMath.angle_eq_pi_sub_div_two_of_dist_eq
      (by rw [dist_comm C B, dist_comm C A, part1 h.1]) hBC
  rw [h₁, h.2.2, angle_comm A B C, h₂, angle_comm B C A]

/-- (3) θ = ∠ABC とおくと，PA = 1/cos θ。 -/
theorem part3 {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q) (hθ : θ = ∠ A B C) :
    dist P A = 1 / cos θ := by
  obtain ⟨-, hAC, -⟩ := h.1.1.ne
  have h₁ := dist_mul_cos_eq_half (h.1.2.1.2.1.trans h.1.2.1.2.2) (ne_PA h.1) hAC
  rw [angle_PAC_eq h, ← hθ, h.2.1] at h₁
  have hcos : cos θ ≠ 0 := by
    intro h₀
    rw [h₀] at h₁
    norm_num at h₁
  rw [eq_div_iff hcos, h₁]
  norm_num

/-- θ = ∠ABC は sin θ > 0，cos θ > 0 を満たす。 -/
theorem sin_pos_and_cos_pos {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q)
    (hθ : θ = ∠ A B C) : 0 < sin θ ∧ 0 < cos θ := by
  refine ⟨?_, ?_⟩
  · rw [hθ]
    exact sin_pos_of_not_collinear (affineIndependent_iff_not_collinear_set.1 h.1.1.1)
  · have h₁ := dist_pos.2 (ne_PA h.1)
    rw [part3 h hθ] at h₁
    exact one_div_pos.1 h₁

/-- 底面 △ABC の面積は S = 4 sin θ cos θ。 -/
theorem area_base {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q) (hθ : θ = ∠ A B C) :
    (μHE[2] (convexHull ℝ {A, B, C})).toReal = 4 * sin θ * cos θ := by
  obtain ⟨hAB, hAC, hBC⟩ := h.1.1.ne
  have hBC2 : dist B C = 2 := by rw [← part1 h.1, h.2.1]
  -- 底辺 AB = 2 · 2cos θ
  have hAB2 : dist A B = 4 * cos θ := by
    have h₁ := dist_mul_cos_eq_half (X := C) (Y := B) (Z := A)
      (by rw [dist_comm C B, dist_comm C A, part1 h.1]) hBC.symm hAB.symm
    rw [angle_comm C B A, ← hθ, dist_comm C B, hBC2, dist_comm B A] at h₁
    linarith
  rw [Set.insert_comm, NyushiMath.area_triangle_sin_hausdorff, ← hθ, dist_comm B A, hAB2, hBC2]
  ring

/-- △ABC の外接円の半径は，正弦定理より QA = 1/sin θ。 -/
theorem dist_QA_eq {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q) (hθ : θ = ∠ A B C) :
    dist Q A = 1 / sin θ := by
  obtain ⟨hQ, hQA, hQB⟩ := part2 h.1
  let T : Affine.Triangle ℝ Space := ⟨![A, B, C], h.1.1.1⟩
  have hR : dist Q A = T.circumradius := by
    refine T.eq_circumradius_of_dist_eq (p := Q) ?_ ?_
    · simpa only [T, H, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
        Set.singleton_union] using hQ
    · intro i
      fin_cases i
      · exact dist_comm _ _
      · exact (dist_comm _ _).trans hQA.symm
      · exact (dist_comm _ _).trans (hQA.trans hQB).symm
  have hs := (sin_pos_and_cos_pos h hθ).1
  have hsin : dist A C / sin (∠ A B C) = 2 * T.circumradius :=
    T.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
  rw [← hR, h.2.1, ← hθ, div_eq_iff hs.ne'] at hsin
  rw [eq_div_iff hs.ne']
  linarith

/-- 高さは PQ = √(1 - 2cos²θ)/(sin θ cos θ) で，1 - 2cos²θ > 0。 -/
theorem dist_PQ_eq {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q) (hθ : θ = ∠ A B C) :
    0 < 1 - 2 * cos θ ^ 2 ∧ dist P Q = √(1 - 2 * cos θ ^ 2) / (sin θ * cos θ) := by
  obtain ⟨hs, hc⟩ := sin_pos_and_cos_pos h hθ
  have hPQ : 0 < dist P Q := dist_pos.2 fun h₀ ↦ h.1.2.1.1 (h₀ ▸ h.1.2.2.1)
  have h₁ := dist_sq_eq_add h.1.2.2 (subset_affineSpan ℝ {A, B, C} (by simp : A ∈ _))
  rw [part3 h hθ, dist_QA_eq h hθ] at h₁
  have h₂ : (dist P Q * (sin θ * cos θ)) ^ 2 = 1 - 2 * cos θ ^ 2 := by
    rw [mul_pow, show dist P Q ^ 2 = (1 / cos θ) ^ 2 - (1 / sin θ) ^ 2 by linarith]
    field_simp
    linarith [sin_sq_add_cos_sq θ]
  refine ⟨h₂ ▸ by positivity, ?_⟩
  rw [eq_div_iff (by positivity), ← h₂, sqrt_sq (by positivity)]

/-- 四面体の体積は V = (1/3) S · PQ = (4/3)√(1 - 2cos²θ)。 -/
theorem V_eq {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q) (hθ : θ = ∠ A B C) :
    V A B C P = 4 / 3 * √(1 - 2 * cos θ ^ 2) := by
  obtain ⟨hs, hc⟩ := sin_pos_and_cos_pos h hθ
  have hdim : Module.finrank ℝ (H A B C).direction = 2 := by
    have hrange : ({A, B, C} : Set Space) = Set.range ![A, B, C] := by
      simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
    rw [H, direction_affineSpan, hrange]
    exact h.1.1.1.finrank_vectorSpan (by simp)
  have hheight : Metric.infDist P (H A B C) = dist P Q := by
    refine NyushiMath.infDist_affineSubspace_eq_dist h.1.2.2.1 ?_
    rw [← neg_sub, Submodule.neg_mem_iff, Submodule.mem_orthogonal']
    exact h.1.2.2.2
  rw [V, NyushiMath.volume_tetrahedron_eq_area_mul_infDist hdim
    (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    (subset_affineSpan ℝ _ (by simp)), hheight, area_base h hθ, (dist_PQ_eq h hθ).2]
  field_simp

/-- t = cos²θ とおくと V/PA = (4/3)√(-2(t - 1/4)² + 1/8)。 -/
theorem ratio_eq {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q) (hθ : θ = ∠ A B C) :
    V A B C P / dist P A = 4 / 3 * √(-2 * (cos θ ^ 2 - 1 / 4) ^ 2 + 1 / 8) := by
  have hc := (sin_pos_and_cos_pos h hθ).2
  rw [V_eq h hθ, part3 h hθ, div_div_eq_mul_div, div_one, mul_assoc,
    show -2 * (cos θ ^ 2 - 1 / 4) ^ 2 + 1 / 8 = (1 - 2 * cos θ ^ 2) * cos θ ^ 2 by ring,
    sqrt_mul (dist_PQ_eq h hθ).1.le, sqrt_sq hc.le]

/-- 最大値の計算：(4/3)√(1/8) = √2/3。 -/
theorem max_value : 4 / 3 * √(1 / 8) = √2 / 3 := by
  rw [show (1 / 8 : ℝ) = 2 * (1 / 4) ^ 2 by norm_num, sqrt_mul (by norm_num),
    sqrt_sq (by norm_num)]
  ring

/-- V/PA ≦ √2/3 で，等号が成り立つのは θ = π/3 のときに限る。 -/
theorem ratio_le {θ : ℝ} {A B C P Q : Space} (h : Setting' A B C P Q) (hθ : θ = ∠ A B C) :
    V A B C P / dist P A ≤ √2 / 3 ∧ (V A B C P / dist P A = √2 / 3 ↔ θ = π / 3) := by
  have hc := (sin_pos_and_cos_pos h hθ).2
  have hlt := (dist_PQ_eq h hθ).1
  have hnn : 0 ≤ -2 * (cos θ ^ 2 - 1 / 4) ^ 2 + 1 / 8 := by
    nlinarith [mul_pos hlt (pow_pos hc 2)]
  rw [ratio_eq h hθ, ← max_value]
  refine ⟨by gcongr; nlinarith [sq_nonneg (cos θ ^ 2 - 1 / 4)], ?_, ?_⟩
  · intro h₁
    have h₂ := (sqrt_inj hnn (by norm_num)).1 (mul_left_cancel₀ (by norm_num) h₁)
    have h₃ : cos θ ^ 2 - 1 / 4 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    -- cos θ > 0 より cos θ = 1/2
    have h₄ : cos θ = cos (π / 3) := by
      rw [cos_pi_div_three]
      exact (pow_left_inj₀ hc.le (by norm_num) two_ne_zero).1 (by linarith)
    exact injOn_cos (hθ ▸ ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩)
      ⟨by positivity, by linarith [pi_pos]⟩ h₄
  · rintro rfl
    rw [cos_pi_div_three]
    norm_num

/-- (4) V/PA の最大値は √2/3 で，そのときの θ の値は π/3。 -/
theorem part4 : IsGreatest ratios (√2 / 3) ∧ maximizers = {π / 3} := by
  -- θ = π/3 となる配置で最大値をとる。
  obtain ⟨A, B, C, P, Q, h, hθ⟩ :=
    exists_setting' (θ := π / 3) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hmax : V A B C P / dist P A = √2 / 3 := (ratio_le h hθ.symm).2.2 rfl
  have hgreat : IsGreatest ratios (√2 / 3) := by
    refine ⟨⟨A, B, C, P, Q, h, hmax⟩, ?_⟩
    rintro r ⟨A', B', C', P', Q', h', rfl⟩
    exact (ratio_le h' rfl).1
  refine ⟨hgreat, Set.eq_singleton_iff_unique_mem.2 ⟨⟨A, B, C, P, Q, h, hθ, hmax ▸ hgreat⟩, ?_⟩⟩
  rintro θ ⟨A', B', C', P', Q', h', hθ', hg⟩
  exact (ratio_le h' hθ'.symm).2.1 (hg.unique hgreat)

namespace Alt.Vector

/-- (1) 別解（ベクトル）：条件の両辺に AB を掛けると AC→·AB→ = BC→·BA→，つまり
(AC→ + BC→)·AB→ = 0。AB→ = AC→ - BC→ だから |AC→|² - |BC→|² = 0。 -/
theorem part1 {A B C P Q : Space} (h : Setting A B C P Q) : dist A C = dist B C := by
  have h₁ : inner ℝ (B - A) (C - A) = inner ℝ (A - B) (C - B) := by
    have h₀ := h.1.2
    simp only [EuclideanGeometry.angle, vsub_eq_sub] at h₀
    rw [dist_comm A C, dist_comm B C, dist_eq_norm, dist_eq_norm] at h₀
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, norm_sub_rev A B]
    linear_combination ‖B - A‖ * h₀
  have h₂ : inner ℝ ((C - A) + (C - B)) ((C - A) - (C - B)) = 0 := by
    rw [← neg_sub B A, inner_neg_left] at h₁
    rw [show (C - A) - (C - B) = B - A by abel, real_inner_comm, inner_add_right]
    linarith
  rw [dist_comm A C, dist_comm B C, dist_eq_norm, dist_eq_norm]
  exact (real_inner_add_sub_eq_zero_iff _ _).1 h₂

end Alt.Vector

end NyushiMath.KyotoPrefMed.Y2026.Medicine.Problem03
