module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Area
import NyushiMath.Lib.ConvexHull
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Integral
import NyushiMath.Lib.Limit
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Triangle

/-!
# 早稲田大学 2026年度入試 教育学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/Education/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.Education.Problem04

open MeasureTheory Set Filter Topology Real EuclideanGeometry

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 原点 O(0, 0)。 -/
noncomputable def O : Plane := !₂[0, 0]

/-- 放物線 y² = x の焦点 F(1/4, 0)。 -/
noncomputable def F : Plane := !₂[1 / 4, 0]

/-- 放物線 y² = x。 -/
def parabola : Set Plane := {X | X 1 ^ 2 = X 0}

/-- 点 P の条件：P(a, b) は放物線 y² = x 上の点で，b > 0，θ = ∠PFO。 -/
def IsP (θ : ℝ) (P : Plane) : Prop := P ∈ parabola ∧ 0 < P 1 ∧ θ = ∠ P F O

/-- 直線 ℓ：点 P と点 F を結ぶ直線。 -/
noncomputable def ell (P : Plane) : Set Plane := line[ℝ, P, F]

/-- 直線 m：点 F と点 O を結ぶ直線。 -/
noncomputable def m : Set Plane := line[ℝ, F, O]

/-- 囲む境界：放物線 y² = x の y ≥ 0 の部分，直線 ℓ，直線 m の和集合。 -/
noncomputable def boundary (P : Plane) : Set Plane := {X ∈ parabola | 0 ≤ X 1} ∪ ell P ∪ m

/-- 放物線 y² = x の y ≥ 0 の部分と直線 ℓ と直線 m により囲まれる部分：境界上にない点のうち，
境界を横切らずに行ける範囲（境界の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
noncomputable def region (P : Plane) : Set Plane :=
  closure {X | X ∉ boundary P ∧ Bornology.IsBounded (connectedComponentIn (boundary P)ᶜ X)}

/-- 囲まれる部分の面積 S。 -/
noncomputable def S (P : Plane) : ℝ := (volume (region P)).toReal

/-- 0 < θ < π の各 θ に対して，条件を満たす点 P がとれる。 -/
theorem exists_isP : ∃ P : ℝ → Plane, ∀ θ ∈ Ioo 0 π, IsP θ (P θ) := by
  -- FP = r とおくと P(1/4 - r cos θ, r sin θ)。放物線上にあるのは r = 1/(2(1 + cos θ)) のとき
  refine ⟨fun θ ↦ !₂[1 / 4 - 1 / (2 * (1 + cos θ)) * cos θ, 1 / (2 * (1 + cos θ)) * sin θ],
    fun θ hθ ↦ ?_⟩
  have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have hc : 0 < 1 + cos θ := by nlinarith [sin_sq_add_cos_sq θ, neg_one_le_cos θ]
  have hr : 0 < 1 / (2 * (1 + cos θ)) := by positivity
  refine ⟨?_, by simpa using mul_pos hr hs, ?_⟩
  · simp only [parabola, mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    linear_combination 4 * sin_sq_add_cos_sq θ
  · have h : |π - θ - π| = θ := by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hθ.1]
    rw [NyushiMath.angle_of_sub_eq_polar (α := π - θ) (β := π) hr (by norm_num : (0 : ℝ) < 1 / 4)
      ?_ ?_ (h.trans_le hθ.2.le), h]
    · ext i
      fin_cases i <;> simp [F, cos_pi_sub, sin_pi_sub]
    · ext i
      fin_cases i <;> simp [F, O]

/-- 焦点と点 P の距離：b > 0 で P(b², b) のとき FP = b² + 1/4。 -/
theorem dist_F_P {θ : ℝ} {P : Plane} (hP : IsP θ P) : dist F P = P 1 ^ 2 + 1 / 4 := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), NyushiMath.dist_sq_eq_fin_two, ← hP.1]
  simp only [F, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- FO = 1/4。 -/
theorem dist_F_O : dist F O = 1 / 4 := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), NyushiMath.dist_sq_eq_fin_two]
  norm_num [F, O]

/-- θ = ∠PFO から FP cos θ = 1/4 - b²。 -/
theorem cos_mul_eq {θ : ℝ} {P : Plane} (hP : IsP θ P) :
    cos θ * (P 1 ^ 2 + 1 / 4) = 1 / 4 - P 1 ^ 2 := by
  have h := NyushiMath.cos_angle_mul_dist_mul_dist_fin_two F P O
  rw [← hP.2.2, dist_F_P hP, dist_F_O, ← hP.1] at h
  simp only [F, O, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linear_combination 4 * h

/-- θ = ∠PFO から FP sin θ = b。 -/
theorem sin_mul_eq {θ : ℝ} {P : Plane} (hP : IsP θ P) :
    sin θ * (P 1 ^ 2 + 1 / 4) = P 1 := by
  have h := NyushiMath.sin_angle_mul_dist_mul_dist_fin_two F P O
  rw [← hP.2.2, dist_F_P hP, dist_F_O, ← hP.1] at h
  have e : (P 1 ^ 2 - F 0) * (O 1 - F 1) - (O 0 - F 0) * (P 1 - F 1) = P 1 / 4 := by
    simp only [F, O, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e, abs_of_pos (by linarith [hP.2.1])] at h
  linear_combination 4 * h

/-- 直線 ℓ の方程式 (x - 1/4) sin θ = -y cos θ に P(b², b) を代入した，b の2次方程式。 -/
theorem quadratic_b {θ : ℝ} {P : Plane} (hP : IsP θ P) :
    P 1 ^ 2 * sin θ + P 1 * cos θ - sin θ / 4 = 0 := by
  have hD : P 1 ^ 2 + 1 / 4 ≠ 0 := by positivity
  refine (mul_eq_zero.1 ?_).resolve_right hD
  linear_combination (P 1 ^ 2 - 1 / 4) * sin_mul_eq hP + P 1 * cos_mul_eq hP

/-- 2次方程式の大きい方の解が b：b = (1 - cos θ)/(2 sin θ)。 -/
theorem b_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {P : Plane} (hP : IsP θ P) :
    P 1 = (1 - cos θ) / (2 * sin θ) := by
  have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have hb := mul_pos hP.2.1 hs
  -- 平方完成して (2b sin θ + cos θ)² = 1
  have h : (2 * P 1 * sin θ + cos θ - 1) * (2 * P 1 * sin θ + cos θ + 1) = 0 := by
    linear_combination 4 * sin θ * quadratic_b hP + sin_sq_add_cos_sq θ
  rw [eq_div_iff (by positivity)]
  rcases mul_eq_zero.1 h with h | h
  · linear_combination h
  · linarith [neg_one_le_cos θ]

/-- 直線 ℓ 上の点：b > 0 で P(b², b) のとき，ℓ の方程式は x = 1/4 + (b - 1/(4b)) y。 -/
theorem mem_ell_iff {P : Plane} (h : P ∈ parabola) (hb : 0 < P 1) (X : Plane) :
    X ∈ ell P ↔ X 0 = 1 / 4 + (P 1 - 1 / (4 * P 1)) * X 1 := by
  have h0 : P 0 = P 1 ^ 2 := h.symm
  rw [ell, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, h0, F, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · intro hX
    refine ⟨1 - X 1 / P 1, ?_⟩
    ext i
    fin_cases i
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, F, Matrix.cons_val_zero,
        Fin.zero_eta, hX, h0]
      field_simp
      ring
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, F, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.mk_one]
      field_simp
      ring

/-- 直線 m は x 軸。 -/
theorem mem_m_iff (X : Plane) : X ∈ m ↔ X 1 = 0 := by
  rw [m, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp [AffineMap.lineMap_apply, F, O]
  · intro hX
    refine ⟨1 - 4 * X 0, ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply, F, O]
      ring
    · simp [AffineMap.lineMap_apply, F, O, hX]

/-- 直線 ℓ と放物線の差：1/4 + (b - 1/(4b))y - y² = (y + 1/(4b))(b - y)。 -/
theorem line_sub_parabola {b : ℝ} (hb : 0 < b) (y : ℝ) :
    1 / 4 + (b - 1 / (4 * b)) * y - y ^ 2 = (y + 1 / (4 * b)) * (b - y) := by
  field_simp
  ring

/-- 囲まれる部分の外：点 (x, y) を (y, x) と並べ替えて表すと，境界上にも 0 < y < b，
y² < x < 1/4 + (b - 1/(4b))y の部分にもない点からは，半直線を通っていくらでも遠くへ行ける。 -/
theorem not_isBounded_of_notMem {b : ℝ} (hb : 0 < b) {B : Set (ℝ × ℝ)}
    (hB : ∀ q, q ∈ B ↔ (q.1 ^ 2 = q.2 ∧ 0 ≤ q.1) ∨
      q.2 = 1 / 4 + (b - 1 / (4 * b)) * q.1 ∨ q.1 = 0)
    {p : ℝ × ℝ} (hp : p ∉ B)
    (hpR : p ∉ regionBetween (fun y ↦ y ^ 2) (fun y ↦ 1 / 4 + (b - 1 / (4 * b)) * y) (Ioo 0 b)) :
    ¬ Bornology.IsBounded (connectedComponentIn Bᶜ p) := by
  obtain ⟨y, x⟩ := p
  simp only [hB (y, x), not_or, not_and'] at hp
  obtain ⟨hp₁, hp₂, hp₃⟩ := hp
  have hsub := line_sub_parabola hb y
  have hb' : 0 < 1 / (4 * b) := by positivity
  rcases lt_or_gt_of_ne hp₂ with hl | hl
  · -- ℓ の左の点は放物線の左にあるので，左向きの半直線
    have h : 0 ≤ y → x < y ^ 2 := by
      intro hy
      by_contra! hx
      have hx' : y ^ 2 < x := lt_of_le_of_ne hx (hp₁ hy)
      have hpos : 0 < (y + 1 / (4 * b)) * (b - y) := by linarith
      have hyb : 0 < b - y := (pos_iff_pos_of_mul_pos hpos).1 (by linarith)
      exact hpR ⟨⟨lt_of_le_of_ne hy (Ne.symm hp₃), by linarith⟩, hx', hl⟩
    refine NyushiMath.not_isBounded_connectedComponentIn_of_below ?_
    rintro ⟨y', x'⟩ hq rfl
    rcases (hB _).1 hq with ⟨h₁, h₂⟩ | h₁ | h₁
    · exact (h h₂).trans_eq h₁
    · exact hl.trans_eq h₁.symm
    · exact absurd h₁ hp₃
  · by_cases h : 0 ≤ y ∧ x < y ^ 2
    · -- ℓ の右で放物線の左の点（y > b）からは，ℓ に平行な半直線
      obtain ⟨hy, hx⟩ := h
      have hyb : b < y := by
        by_contra! hyb
        have : 0 ≤ (y + 1 / (4 * b)) * (b - y) := mul_nonneg (by linarith) (by linarith)
        linarith
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, b - 1 / (4 * b)))
        (by simp) fun t ht hq ↦ ?_
      rcases (hB _).1 hq with ⟨h₁, -⟩ | h₁ | h₁ <;> dsimp only at h₁
      · have : 0 ≤ t * (2 * y - (b - 1 / (4 * b))) := mul_nonneg ht (by linarith)
        nlinarith [sq_nonneg t]
      · linarith
      · linarith
    · -- 残りの点は境界の右にあるので，右向きの半直線
      refine NyushiMath.not_isBounded_connectedComponentIn_of_above ?_
      rintro ⟨y', x'⟩ hq rfl
      rcases (hB _).1 hq with ⟨h₁, h₂⟩ | h₁ | h₁
      · exact lt_of_le_of_ne (h₁.symm.trans_le (not_lt.1 fun h' ↦ h ⟨h₂, h'⟩))
          fun h' ↦ hp₁ h₂ (h₁.trans h')
      · exact h₁.trans_lt hl
      · exact absurd h₁ hp₃

/-- 囲まれる部分は 0 ≤ y ≤ b，y² ≤ x ≤ 1/4 + (b - 1/(4b))y の部分（放物線と ℓ の間）。 -/
theorem mem_region_iff {P : Plane} (h : P ∈ parabola) (hb : 0 < P 1) (X : Plane) :
    X ∈ region P ↔ X 1 ∈ Icc 0 (P 1) ∧
      X 0 ∈ Icc (X 1 ^ 2) (1 / 4 + (P 1 - 1 / (4 * P 1)) * X 1) := by
  obtain ⟨e, he⟩ : ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, ∀ q : ℝ × ℝ, e q = !₂[q.2, q.1] :=
    ⟨(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm),
      fun q ↦ by ext i; fin_cases i <;> simp⟩
  have hX : e (X 1, X 0) = X := by rw [he]; ext i; fin_cases i <;> rfl
  have hB : ∀ q, q ∈ e ⁻¹' boundary P ↔ (q.1 ^ 2 = q.2 ∧ 0 ≤ q.1) ∨
      q.2 = 1 / 4 + (P 1 - 1 / (4 * P 1)) * q.1 ∨ q.1 = 0 := fun q ↦ by
    simp [boundary, he, mem_ell_iff h hb, mem_m_iff, parabola, or_assoc]
  have hpos : ∀ y ∈ Ioo 0 (P 1), y ^ 2 < 1 / 4 + (P 1 - 1 / (4 * P 1)) * y := fun y hy ↦ by
    have hb' : 0 < 1 / (4 * P 1) := by positivity
    have := mul_pos (by linarith [hy.1] : 0 < y + 1 / (4 * P 1)) (sub_pos.2 hy.2)
    linarith [line_sub_parabola hb y]
  have key : e ⁻¹' region P = {q | q.1 ∈ Icc 0 (P 1) ∧
      q.2 ∈ Icc (q.1 ^ 2) (1 / 4 + (P 1 - 1 / (4 * P 1)) * q.1)} := by
    rw [region, NyushiMath.preimage_closure_enclosed]
    refine NyushiMath.closure_enclosed_eq_between_of_graphs_lines (by fun_prop) (by fun_prop) hb
      hpos (fun q hq hy ↦ ?_) (fun y hy ↦ (hB _).2 (.inl ⟨rfl, hy.1.le⟩))
      (fun y _ ↦ (hB _).2 (.inr (.inl rfl))) ?_
      fun p hp hy ↦ not_isBounded_of_notMem hb hB hp fun h' ↦ hy h'.1
    · rcases (hB q).1 hq with ⟨h₁, -⟩ | h₁ | h₁
      exacts [.inl h₁.symm, .inr h₁, absurd h₁ hy.1.ne']
    · rintro q (h₁ | h₁) hq
      · exact (hB q).2 (.inr (.inr h₁))
      · -- y = b では2つの境界が交わる
        have := line_sub_parabola hb q.1
        rw [h₁, sub_self, mul_zero] at this
        refine (hB q).2 (.inr (.inl ?_))
        rw [h₁] at hq ⊢
        linarith [hq.1, hq.2]
  rw [← hX, ← mem_preimage, key, hX]
  rfl

/-- 面積を y で積分する：S = ∫_0^b (1/4 + (b - 1/(4b))y - y²) dy。 -/
theorem S_eq_integral {P : Plane} (h : P ∈ parabola) (hb : 0 < P 1) :
    S P = ∫ y in 0..P 1, (1 / 4 + (P 1 - 1 / (4 * P 1)) * y - y ^ 2) := by
  have hset : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region P =
      {p | p.2 ∈ Icc 0 (P 1) ∧ p.1 ∈ Icc (p.2 ^ 2) (1 / 4 + (P 1 - 1 / (4 * P 1)) * p.2)} := by
    ext p
    exact mem_region_iff h hb _
  rw [S, ← NyushiMath.volume_preimage_toLp_fin_two, hset]
  refine NyushiMath.area_between_y (f := fun y ↦ y ^ 2)
    (g := fun y ↦ 1 / 4 + (P 1 - 1 / (4 * P 1)) * y) hb.le
    (Continuous.integrableOn_Icc (by fun_prop)) (Continuous.integrableOn_Icc (by fun_prop))
    fun y hy ↦ ?_
  have hb' : 0 < 1 / (4 * P 1) := by positivity
  have := mul_nonneg (by linarith [hy.1] : 0 ≤ y + 1 / (4 * P 1)) (sub_nonneg.2 hy.2)
  linarith [line_sub_parabola hb y]

/-- 台形から放物線の左側を除いて S = (1/2)(b² + 1/4)b - ∫_0^b y² dy = b³/6 + b/8。 -/
theorem S_eq {P : Plane} (h : P ∈ parabola) (hb : 0 < P 1) :
    S P = P 1 ^ 3 / 6 + P 1 / 8 := by
  have htrap : ∫ y in 0..P 1, (1 / 4 + (P 1 - 1 / (4 * P 1)) * y) =
      1 / 2 * (P 1 ^ 2 + 1 / 4) * P 1 := by
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    field_simp
    ring
  rw [S_eq_integral h hb, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), htrap, integral_pow]
  ring

/-- θ → +0 のとき b/θ = (1/4)(sin(θ/2)/(θ/2))²・(θ/sin θ) → 1/4。 -/
theorem tendsto_b_div {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ P θ 1 / θ) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have hhalf : Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact (half_pos hθ).ne'
  have h := (((tendsto_sin_div_nhdsNE_zero.comp hhalf).pow 2).const_mul (1 / 4)).mul
    ((tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)).inv₀ one_ne_zero)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
  have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have hθ₀ := hθ.1
  -- 1 - cos θ = 2 sin²(θ/2)
  have hc : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ θ two_ne_zero]
  rw [b_eq hθ (hP θ hθ), hc]
  field_simp
  ring

/-- (1) 0 < θ < π の範囲で θ → 0 のとき，S/θ の極限は 1/32。 -/
theorem part1 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ S (P θ) / θ) (𝓝[>] 0) (𝓝 (1 / 32)) := by
  -- S/θ = (1/6)(b/θ)³θ² + (1/8)(b/θ)
  have hb := tendsto_b_div hP
  have hθ : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (((hb.pow 3).const_mul (1 / 6)).mul (hθ.pow 2)).add (hb.const_mul (1 / 8))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
  have hθ₀ := hθ.1
  rw [S_eq (hP θ hθ).1 (hP θ hθ).2.1]
  field_simp

/-- θ → π - 0 のとき t = π - θ → +0。 -/
theorem tendsto_pi_sub : Tendsto (fun θ ↦ π - θ) (𝓝[<] π) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun θ : ℝ ↦ π - θ := by fun_prop
    simpa using (this.tendsto π).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact sub_pos.2 hθ

/-- t = π - θ とおくと，θ → π - 0 のとき tb = (t/sin t)・(1 + cos t)/2 → 1。 -/
theorem tendsto_mul_b {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ (π - θ) * P θ 1) (𝓝[<] π) (𝓝 1) := by
  have hcos : Tendsto (fun t ↦ (1 + cos t) / 2) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun t ↦ (1 + cos t) / 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (((tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)).inv₀
    one_ne_zero).mul hcos).comp
    tendsto_pi_sub
  rw [inv_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with θ hθ
  have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have ht : 0 < π - θ := sub_pos.2 hθ.2
  simp only [Function.comp_apply, sin_pi_sub, cos_pi_sub, b_eq hθ (hP θ hθ)]
  field_simp
  ring

/-- (2) 0 < θ < π の範囲で θ → π のとき，(π - θ)³S の極限は 1/6。 -/
theorem part2 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ (π - θ) ^ 3 * S (P θ)) (𝓝[<] π) (𝓝 (1 / 6)) := by
  -- t³S = (1/6)(tb)³ + (1/8)t²(tb)
  have hb := tendsto_mul_b hP
  have ht := tendsto_nhds_of_tendsto_nhdsWithin tendsto_pi_sub
  have h := ((hb.pow 3).const_mul (1 / 6)).add (((ht.pow 2).mul hb).const_mul (1 / 8))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with θ hθ
  rw [S_eq (hP θ hθ).1 (hP θ hθ).2.1]
  ring

namespace Alt.Polar

/-- 別解（極方程式）の補題：点 P から準線 x = -1/4 までの距離は FP に等しく，FP = 1/2 - FP cos θ。
よって FP = 1/(2(1 + cos θ))。 -/
theorem dist_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {P : Plane} (hP : IsP θ P) :
    dist F P = 1 / (2 * (1 + cos θ)) := by
  have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have hc : 0 < 1 + cos θ := by nlinarith [sin_sq_add_cos_sq θ, neg_one_le_cos θ]
  rw [dist_F_P hP, eq_div_iff (by positivity)]
  linear_combination 2 * cos_mul_eq hP

/-- 別解（極方程式）の補題：b = FP sin θ = sin θ/(2(1 + cos θ))。 -/
theorem b_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {P : Plane} (hP : IsP θ P) :
    P 1 = sin θ / (2 * (1 + cos θ)) := by
  rw [← sin_mul_eq hP, ← dist_F_P hP, dist_eq hθ hP]
  ring

/-- 別解（極方程式）の補題：放物線と直線 OP（x = by）で囲まれた部分の面積は b³/6。 -/
theorem integral_segment (b : ℝ) : ∫ y in 0..b, (b * y - y ^ 2) = b ^ 3 / 6 := by
  have h := NyushiMath.integral_sub_mul_sub 0 b
  rw [sub_zero] at h
  rw [← neg_neg (b ^ 3 / 6), ← neg_div, ← h, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- 別解（極方程式）の補題：三角形 POF の面積は b/8。 -/
theorem area_triangle_POF (P : Plane) (hb : 0 < P 1) :
    (volume (convexHull ℝ {P, O, F})).toReal = P 1 / 8 := by
  rw [NyushiMath.area_triangle_fin_two]
  have e : (O 0 - P 0) * (F 1 - P 1) - (F 0 - P 0) * (O 1 - P 1) = P 1 / 4 := by
    simp only [F, O, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e, abs_of_pos (by linarith)]
  ring

/-- 別解（極方程式）の補題：線分 OP で分けて，
S = (放物線と OP で囲まれた部分の面積) + △POF。 -/
theorem S_eq {P : Plane} (h : P ∈ parabola) (hb : 0 < P 1) :
    S P = (∫ y in 0..P 1, (P 1 * y - y ^ 2)) + (volume (convexHull ℝ {P, O, F})).toReal := by
  -- △POF の面積を y で積分した形
  have htri : ∫ y in 0..P 1, (1 / 4 + (P 1 - 1 / (4 * P 1)) * y - P 1 * y) = P 1 / 8 := by
    rw [intervalIntegral.integral_congr (g := fun y ↦ 1 / 4 - 1 / (4 * P 1) * y)
      fun y _ ↦ by ring, intervalIntegral.integral_sub (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    field_simp
    ring
  rw [area_triangle_POF P hb, ← htri, S_eq_integral h hb, ← intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- (1) 別解（極方程式）：0 < θ < π の範囲で θ → 0 のとき，S/θ の極限は 1/32。 -/
theorem part1 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ S (P θ) / θ) (𝓝[>] 0) (𝓝 (1 / 32)) := by
  -- S/θ = ((1/6)b² + 1/8)・(1/(2(1 + cos θ)))・(sin θ/θ)
  have hr : Tendsto (fun θ ↦ 1 / (2 * (1 + cos θ))) (𝓝[>] 0) (𝓝 (1 / 4)) := by
    have : ContinuousAt (fun θ ↦ 1 / (2 * (1 + cos θ))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    norm_num at h ⊢
    exact h
  have hsin : Tendsto sin (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_sin.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hs := tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have h := ((((hr.mul hsin).pow 2).const_mul (1 / 6)).add_const (1 / 8)).mul (hr.mul hs)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
  rw [S_eq (hP θ hθ).1 (hP θ hθ).2.1, integral_segment, area_triangle_POF _ (hP θ hθ).2.1,
    b_eq hθ (hP θ hθ)]
  have hc : 1 + cos θ ≠ 0 := by nlinarith [sin_sq_add_cos_sq θ, sin_pos_of_mem_Ioo hθ]
  have hθ₀ := hθ.1
  field_simp

/-- (2) 別解（極方程式）：0 < θ < π の範囲で θ → π のとき，(π - θ)³S の極限は 1/6。 -/
theorem part2 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ (π - θ) ^ 3 * S (P θ)) (𝓝[<] π) (𝓝 (1 / 6)) := by
  -- t = π - θ とおくと tb = (sin t/t)/(2(1 - cos t)/t²) → 1
  have hb : Tendsto (fun θ ↦ (π - θ) * P θ 1) (𝓝[<] π) (𝓝 1) := by
    have h := ((tendsto_sin_div_nhdsNE_zero.div (NyushiMath.tendsto_one_sub_cos_div_sq.const_mul 2)
      (by norm_num)).mono_left (nhdsGT_le_nhdsNE 0)).comp tendsto_pi_sub
    norm_num at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT pi_pos] with θ hθ
    have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
    have hc : 0 < 1 + cos θ := by nlinarith [sin_sq_add_cos_sq θ, neg_one_le_cos θ]
    have ht : 0 < π - θ := sub_pos.2 hθ.2
    simp only [Function.comp_apply, Pi.div_apply, sin_pi_sub, cos_pi_sub, sub_neg_eq_add,
      b_eq hθ (hP θ hθ)]
    field_simp
  have ht := tendsto_nhds_of_tendsto_nhdsWithin tendsto_pi_sub
  have h := ((hb.pow 3).const_mul (1 / 6)).add (((ht.pow 2).mul hb).const_mul (1 / 8))
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with θ hθ
  rw [S_eq (hP θ hθ).1 (hP θ hθ).2.1, integral_segment, area_triangle_POF _ (hP θ hθ).2.1]
  ring

end Alt.Polar

namespace Alt.Squeeze

/-- 別解（はさみうち）の補題：直線 ℓ の傾きの逆数は b - 1/(4b) = -cos θ/sin θ。 -/
theorem slope_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {P : Plane} (hP : IsP θ P) :
    P 1 - 1 / (4 * P 1) = -(cos θ / sin θ) := by
  have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have hb := hP.2.1
  field_simp
  linear_combination 4 * quadratic_b hP

/-- 別解（はさみうち）の補題：△OFP は囲まれる部分に含まれる。 -/
theorem triangle_subset_region {P : Plane} (h : P ∈ parabola) (hb : 0 < P 1) :
    convexHull ℝ {O, F, P} ⊆ region P := by
  intro X hX
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := NyushiMath.mem_convexHull_triangle_iff.1 hX
  have h0 : P 0 = P 1 ^ 2 := h.symm
  rw [mem_region_iff h hb]
  have e₀ : (O + s • (F - O) + t • (P - O)) 0 = s / 4 + t * P 1 ^ 2 := by
    simp [O, F, h0]
    ring
  have e₁ : (O + s • (F - O) + t • (P - O)) 1 = t * P 1 := by simp [O, F]
  have e₂ : (P 1 - 1 / (4 * P 1)) * (t * P 1) = t * (P 1 ^ 2 - 1 / 4) := by field_simp
  rw [e₀, e₁, e₂]
  have ht1 : 0 ≤ 1 - t := by linarith
  refine ⟨⟨by positivity, by nlinarith⟩, ?_, by nlinarith⟩
  nlinarith [mul_nonneg (mul_nonneg ht ht1) (sq_nonneg (P 1))]

/-- 別解（はさみうち）の補題：0 < θ < π/2 のとき，ℓ と y 軸の交点を Q(0, (1/4)tan θ) とすると，
囲まれる部分は △OFQ に含まれる。 -/
theorem region_subset_triangle {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) {P : Plane} (hP : IsP θ P) :
    region P ⊆ convexHull ℝ {O, F, !₂[0, tan θ / 4]} := by
  intro X hX
  rw [mem_region_iff hP.1 hP.2.1, slope_eq ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩ hP] at hX
  obtain ⟨⟨hy, -⟩, hx, hx'⟩ := hX
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  refine NyushiMath.mem_convexHull_triangle_iff.2
    ⟨4 * X 0, 4 * (cos θ / sin θ * X 1), by nlinarith [sq_nonneg (X 1)], by positivity,
      by linarith, ?_⟩
  ext i
  fin_cases i
  · simp [O, F]
    ring
  · simp [O, F, tan_eq_sin_div_cos]
    field_simp

/-- 別解（はさみうち）の補題：0 < θ < π/2 のとき
△OFP = (1/8)FP sin θ ≤ S ≤ △OFQ = (1/32)tan θ。 -/
theorem S_mem_Icc {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) {P : Plane} (hP : IsP θ P) :
    S P ∈ Icc (1 / 8 * dist F P * sin θ) (1 / 32 * tan θ) := by
  have htan : 0 < tan θ := tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have hfin : volume (convexHull ℝ {O, F, (!₂[0, tan θ / 4] : Plane)}) ≠ ⊤ :=
    ((toFinite _).isCompact_convexHull (𝕜 := ℝ)).measure_ne_top
  have hsub := region_subset_triangle hθ hP
  have h₁ : (volume (convexHull ℝ {O, F, P})).toReal = 1 / 8 * dist F P * sin θ := by
    rw [NyushiMath.area_triangle_fin_two, dist_F_P hP]
    have e : (F 0 - O 0) * (P 1 - O 1) - (P 0 - O 0) * (F 1 - O 1) = P 1 / 4 := by
      simp only [F, O, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e, abs_of_pos (by linarith [hP.2.1])]
    linear_combination -sin_mul_eq hP / 8
  have h₂ : (volume (convexHull ℝ {O, F, (!₂[0, tan θ / 4] : Plane)})).toReal =
      1 / 32 * tan θ := by
    rw [NyushiMath.area_triangle_fin_two]
    have e : (F 0 - O 0) * ((!₂[0, tan θ / 4] : Plane) 1 - O 1) -
        ((!₂[0, tan θ / 4] : Plane) 0 - O 0) * (F 1 - O 1) = tan θ / 16 := by
      simp only [F, O, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [e, abs_of_pos (by linarith)]
    ring
  rw [← h₁, ← h₂]
  exact ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono hsub))
    (measure_mono (triangle_subset_region hP.1 hP.2.1)),
    ENNReal.toReal_mono hfin (measure_mono hsub)⟩

/-- (1) 別解（はさみうち）：0 < θ < π の範囲で θ → 0 のとき，S/θ の極限は 1/32。 -/
theorem part1 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ S (P θ) / θ) (𝓝[>] 0) (𝓝 (1 / 32)) := by
  have hs := tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have hcos : Tendsto cos (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_cos.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  -- θ → +0 のとき FP → 1/4
  have hr : Tendsto (fun θ ↦ dist F (P θ)) (𝓝[>] 0) (𝓝 (1 / 4)) := by
    have h := ((hcos.const_add 1).const_mul 2).inv₀ (by norm_num)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
    rw [Alt.Polar.dist_eq hθ (hP θ hθ), mul_comm, ← one_div, ← one_div_mul_one_div]
  have hl := (hr.const_mul (1 / 8)).mul hs
  have hu := (hs.div hcos one_ne_zero).const_mul (1 / 32)
  norm_num at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT pi_div_two_pos] with θ hθ
    have h := (S_mem_Icc hθ (hP θ ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩)).1
    have := div_le_div_of_nonneg_right h hθ.1.le
    rw [mul_div_assoc] at this
    norm_num at this
    exact this
  · filter_upwards [Ioo_mem_nhdsGT pi_div_two_pos] with θ hθ
    have h := (S_mem_Icc hθ (hP θ ⟨hθ.1, by linarith [hθ.2, pi_pos]⟩)).2
    refine (div_le_div_of_nonneg_right h hθ.1.le).trans_eq ?_
    simp only [tan_eq_sin_div_cos]
    ring

/-- 別解（はさみうち）の補題：π/2 < θ < π のとき，放物線 y² = x 全体と ℓ で囲まれた部分の面積は
(1/6)(1/sin θ)³ で，そのうち x 軸より下の部分の面積は 0 以上 1 以下。よって
(1/6)(1/sin θ)³ - 1 ≤ S ≤ (1/6)(1/sin θ)³。 -/
theorem S_mem_Icc' {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) π) {P : Plane} (hP : IsP θ P) :
    S P ∈ Icc (1 / 6 * (1 / sin θ) ^ 3 - 1) (1 / 6 * (1 / sin θ) ^ 3) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, pi_pos]) hθ.2
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, pi_pos])
  have hb := hP.2.1
  -- ℓ と放物線のもう1つの交点の y 座標は α = -1/(4b)
  set b := P 1 with hb_def
  set α := -(1 / (4 * b)) with hα
  have hα₀ : α < 0 := by rw [hα]; exact neg_neg_of_pos (by positivity)
  have hD : b - α = 1 / sin θ := by
    have h := sin_mul_eq hP
    rw [← hb_def] at h
    rw [hα]
    field_simp
    linear_combination 4 * h
  have hint : ∀ p q : ℝ, IntervalIntegrable
      (fun y ↦ 1 / 4 + (b - 1 / (4 * b)) * y - y ^ 2) volume p q := fun p q ↦
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hfac : ∀ y, 1 / 4 + (b - 1 / (4 * b)) * y - y ^ 2 = (y - α) * (b - y) := fun y ↦ by
    rw [line_sub_parabola hb, hα, sub_neg_eq_add]
  have hall : ∫ y in α..b, (1 / 4 + (b - 1 / (4 * b)) * y - y ^ 2) = 1 / 6 * (1 / sin θ) ^ 3 := by
    rw [intervalIntegral.integral_congr (g := fun y ↦ -((y - α) * (y - b)))
      fun y _ ↦ (hfac y).trans (by ring), intervalIntegral.integral_neg,
      NyushiMath.integral_sub_mul_sub, hD]
    ring
  -- b ≥ 1/2 なので -1/2 ≤ α，x 軸より下で横幅は 1/4 以下
  have hslope : 0 ≤ b - 1 / (4 * b) := by
    rw [slope_eq ⟨by linarith [hθ.1, pi_pos], hθ.2⟩ hP, ← neg_div]
    exact div_nonneg (by linarith) hs.le
  have hα₁ : -1 ≤ α := by
    rw [hα, neg_le_neg_iff]
    by_contra! h
    have h1 : 1 / (4 * b) * b = 1 / 4 := by field_simp
    nlinarith
  have hT₀ : 0 ≤ ∫ y in α..0, (1 / 4 + (b - 1 / (4 * b)) * y - y ^ 2) :=
    intervalIntegral.integral_nonneg hα₀.le fun y hy ↦ by
      rw [hfac]
      exact mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])
  have hT₁ : ∫ y in α..0, (1 / 4 + (b - 1 / (4 * b)) * y - y ^ 2) ≤ 1 := by
    have h := intervalIntegral.integral_mono_on hα₀.le (hint α 0)
      (intervalIntegrable_const (c := (1 / 4 : ℝ))) fun y hy ↦ by
        nlinarith [sq_nonneg y, mul_nonneg hslope (neg_nonneg.2 hy.2)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hint α 0) (hint 0 b)
  rw [S_eq_integral hP.1 hP.2.1, ← hb_def]
  constructor <;> linarith

/-- (2) 別解（はさみうち）：0 < θ < π の範囲で θ → π のとき，(π - θ)³S の極限は 1/6。 -/
theorem part2 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ (π - θ) ^ 3 * S (P θ)) (𝓝[<] π) (𝓝 (1 / 6)) := by
  -- (1/6)(t/sin t)³（t = π - θ）→ 1/6
  have hu : Tendsto (fun θ ↦ 1 / 6 * ((π - θ) / sin (π - θ)) ^ 3) (𝓝[<] π) (𝓝 (1 / 6)) := by
    have h := ((((tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE 0)).inv₀ one_ne_zero).comp
      tendsto_pi_sub).pow 3).const_mul (1 / 6)
    simpa [Function.comp_def] using h
  have hl := hu.sub ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_pi_sub).pow 3)
  norm_num at hl
  have hmem : Ioo (π / 2) π ∈ 𝓝[<] π := Ioo_mem_nhdsLT (by linarith [pi_pos])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hmem] with θ hθ
    have h := (S_mem_Icc' hθ (hP θ ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)).1
    have := mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.2 hθ.2.le) 3)
    refine le_trans (le_of_eq ?_) this
    ring_nf
  · filter_upwards [hmem] with θ hθ
    have h := (S_mem_Icc' hθ (hP θ ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)).2
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.2 hθ.2.le) 3)).trans_eq ?_
    rw [sin_pi_sub]
    ring

end Alt.Squeeze

namespace Alt.PolarArea

/-- F を極，半直線 FO を始線とする放物線 y² = x の極方程式 r(φ) = 1/(2(1 + cos φ))。 -/
noncomputable def r (φ : ℝ) : ℝ := 1 / (2 * (1 + cos φ))

/-- 0 ≦ φ < π のとき 1 + cos φ > 0。 -/
theorem one_add_cos_pos {φ : ℝ} (hφ : φ ∈ Ico 0 π) : 0 < 1 + cos φ := by
  have h := strictAntiOn_cos ⟨hφ.1, hφ.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hφ.2
  rw [cos_pi] at h
  linarith

/-- 極座標 (ρ, φ)（始線は FO）の点 (1/4 - ρ cos φ, ρ sin φ)（ρ ≧ 0，0 ≦ φ < π）が放物線上か
その右側にあることは，ρ ≦ r(φ) と同値：準線 x = -1/4 までの距離 1/2 - ρ cos φ が ρ 以上であること。 -/
theorem sq_le_iff {ρ φ : ℝ} (hρ : 0 ≤ ρ) (hφ : φ ∈ Ico 0 π) :
    (ρ * sin φ) ^ 2 ≤ 1 / 4 - ρ * cos φ ↔ ρ ≤ r φ := by
  have hc := one_add_cos_pos hφ
  have hfac : 1 / 4 - ρ * cos φ - (ρ * sin φ) ^ 2 =
      (1 / 2 - ρ * (1 + cos φ)) * (1 / 2 + ρ * (1 - cos φ)) := by
    linear_combination -ρ ^ 2 * sin_sq_add_cos_sq φ
  have hpos : 0 < 1 / 2 + ρ * (1 - cos φ) := by
    linarith [mul_nonneg hρ (sub_nonneg.2 (cos_le_one φ))]
  rw [← sub_nonneg, hfac, mul_nonneg_iff_of_pos_right hpos, r, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- 極座標 (ρ, φ)（ρ > 0，0 ≦ φ ≦ π）の点が直線 ℓ：x = 1/4 - (cos θ/sin θ)y 上かその左側にあることは，
φ ≦ θ と同値。 -/
theorem le_line_iff {ρ φ θ : ℝ} (hρ : 0 < ρ) (hφ : φ ∈ Icc 0 π) (hθ : θ ∈ Ioo 0 π) :
    1 / 4 - ρ * cos φ ≤ 1 / 4 + -(cos θ / sin θ) * (ρ * sin φ) ↔ φ ≤ θ := by
  have hs : 0 < sin θ := sin_pos_of_mem_Ioo hθ
  have h : 1 / 4 + -(cos θ / sin θ) * (ρ * sin φ) - (1 / 4 - ρ * cos φ) =
      ρ / sin θ * sin (θ - φ) := by
    rw [sin_sub]
    field_simp
    ring
  rw [← sub_nonneg, h, mul_nonneg_iff_of_pos_left (by positivity)]
  constructor
  · intro h'
    by_contra! hlt
    exact absurd h' (not_le.2 (sin_neg_of_neg_of_neg_pi_lt (by linarith)
      (by linarith [hφ.2, hθ.1])))
  · intro h'
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hφ.1, hθ.2])

/-- 囲まれる部分は，線分 FX（X は放物線上の点）が始線 FO から FP まで動くときに通過する部分，
つまり 0 ≦ φ ≦ θ，0 ≦ ρ ≦ r(φ) の部分。x 軸の正の向きから測った偏角 α = π - φ で表す。 -/
theorem mem_region_iff_polar {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {P : Plane} (hP : IsP θ P) (x y : ℝ) :
    (!₂[x + 1 / 4, y] : Plane) ∈ region P ↔
      ∃ α ∈ Icc (π - θ) π, ∃ ρ ∈ Icc 0 (r (π - α)), (x, y) = (ρ * cos α, ρ * sin α) := by
  rw [mem_region_iff hP.1 hP.2.1, Alt.Squeeze.slope_eq hθ hP]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hy, -⟩, h₁, h₂⟩
    rcases eq_or_ne (⟨x, y⟩ : ℂ) 0 with hz | hz
    · -- 極 F
      have hx0 : x = 0 := congrArg Complex.re hz
      have hy0 : y = 0 := congrArg Complex.im hz
      exact ⟨π, ⟨by linarith [hθ.1], le_rfl⟩, 0, ⟨le_rfl, by simp [r]⟩, by simp [hx0],
        by simp [hy0]⟩
    · have hρ := norm_pos_iff.2 hz
      have hx' := Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)
      have hy' := Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)
      have hα₀ := Complex.arg_nonneg_iff.2 (show 0 ≤ (⟨x, y⟩ : ℂ).im from hy)
      have hα₁ := Complex.arg_le_pi (⟨x, y⟩ : ℂ)
      set ρ := ‖(⟨x, y⟩ : ℂ)‖
      set α := Complex.arg ⟨x, y⟩
      dsimp only at hx' hy'
      have hφ : π - α ≤ θ := by
        rw [← le_line_iff hρ ⟨by linarith, by linarith⟩ hθ, cos_pi_sub, sin_pi_sub, hy']
        linarith
      refine ⟨α, ⟨by linarith, hα₁⟩, ρ, ⟨hρ.le, ?_⟩, hx'.symm, hy'.symm⟩
      rw [← sq_le_iff hρ.le ⟨by linarith, by linarith [hθ.2]⟩, cos_pi_sub, sin_pi_sub, hy']
      linarith
  · rintro ⟨α, ⟨hα₀, hα₁⟩, ρ, ⟨hρ₀, hρ⟩, rfl, rfl⟩
    have hy : 0 ≤ ρ * sin α :=
      mul_nonneg hρ₀ (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) hα₁)
    have h₁ : (ρ * sin α) ^ 2 ≤ ρ * cos α + 1 / 4 := by
      have h := (sq_le_iff hρ₀ ⟨by linarith, by linarith [hθ.2]⟩).2 hρ
      rw [cos_pi_sub, sin_pi_sub] at h
      linarith
    have h₂ : ρ * cos α + 1 / 4 ≤ 1 / 4 + -(cos θ / sin θ) * (ρ * sin α) := by
      rcases hρ₀.eq_or_lt with rfl | hρ'
      · simp
      · have h := (le_line_iff hρ' ⟨by linarith, by linarith [hθ.2]⟩ hθ).2
          (show π - α ≤ θ by linarith)
        rw [cos_pi_sub, sin_pi_sub] at h
        linarith
    refine ⟨⟨hy, ?_⟩, h₁, h₂⟩
    -- 放物線の右側で ℓ の左側の点は y ≦ b
    have hb := hP.2.1
    have h := line_sub_parabola hb (ρ * sin α)
    rw [Alt.Squeeze.slope_eq hθ hP] at h
    have hb' : 0 < 1 / (4 * P 1) := by positivity
    linarith [nonneg_of_mul_nonneg_right (h ▸ by linarith :
      0 ≤ (ρ * sin α + 1 / (4 * P 1)) * (P 1 - ρ * sin α)) (by linarith)]

/-- 極座標の面積公式：S = (1/2)∫_0^θ r(φ)² dφ。 -/
theorem S_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 π) {P : Plane} (hP : IsP θ P) :
    S P = ∫ φ in 0..θ, 1 / 2 * r φ ^ 2 := by
  have hset : (fun p : ℝ × ℝ ↦ (!₂[p.1, p.2] : Plane)) ⁻¹' region P =
      (fun p ↦ p + (-(1 / 4), 0)) ⁻¹' {p : ℝ × ℝ | ∃ α ∈ Icc (π - θ) π,
        ∃ ρ ∈ Icc 0 (r (π - α)), p = (ρ * cos α, ρ * sin α)} := by
    ext ⟨x, y⟩
    have h := mem_region_iff_polar hθ hP (x + -(1 / 4)) y
    rw [show x + -(1 / 4) + 1 / 4 = x by ring] at h
    simpa only [mem_preimage, Prod.mk_add_mk, add_zero, mem_ofPred_eq] using h
  have hmem : ∀ α ∈ Icc (π - θ) π, π - α ∈ Ico 0 π := fun α hα ↦
    ⟨by linarith [hα.2], by linarith [hα.1, hθ.2]⟩
  rw [S, ← NyushiMath.volume_preimage_toLp_fin_two, hset, measure_preimage_add_right,
    NyushiMath.area_polar (ρ := fun α ↦ r (π - α)) (by linarith [hθ.1])
      (by linarith [hθ.2, pi_pos]) ?_ ?_,
    intervalIntegral.integral_comp_sub_left (fun φ ↦ 1 / 2 * r φ ^ 2), sub_self, sub_sub_cancel]
  · unfold r
    exact continuousOn_const.div (by fun_prop) fun α hα ↦
      (mul_pos two_pos (one_add_cos_pos (hmem α hα))).ne'
  · intro α hα
    have := one_add_cos_pos (hmem α hα)
    simp only [r]
    positivity

/-- (1) 別解（極座標の面積公式）：0 < θ < π の範囲で θ → 0 のとき，S/θ の極限は 1/32。
S = (1/2)∫_0^θ r(φ)² dφ なので，微分積分学の基本定理より極限は (1/2)r(0)² = (1/2)(1/4)²。 -/
theorem part1 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ S (P θ) / θ) (𝓝[>] 0) (𝓝 (1 / 32)) := by
  have hne : ∀ φ ∈ Ioo (-π) π, 2 * (1 + cos φ) ≠ 0 := fun φ hφ ↦ by
    have := one_add_cos_pos (φ := |φ|) ⟨abs_nonneg _, abs_lt.2 hφ⟩
    rw [cos_abs] at this
    positivity
  have hcont : ContinuousOn (fun φ ↦ 1 / 2 * r φ ^ 2) (Ioo (-π) π) := by
    unfold r
    exact continuousOn_const.mul ((continuousOn_const.div (by fun_prop) hne).pow 2)
  have h0 : (0 : ℝ) ∈ Ioo (-π) π := ⟨by linarith [pi_pos], pi_pos⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (f := fun φ ↦ 1 / 2 * r φ ^ 2) (by simp)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo 0 h0) (hcont.continuousAt (isOpen_Ioo.mem_nhds h0))
  have hval : 1 / 2 * r 0 ^ 2 = 1 / 32 := by
    rw [r, cos_zero]
    norm_num
  rw [hval] at hd
  refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
  rw [slope_def_field, intervalIntegral.integral_same, sub_zero, sub_zero, S_eq hθ (hP θ hθ)]

/-- 1 + cos φ = 2cos²(φ/2) なので，u = tan(φ/2) と置換して
S = (1/2)∫_0^θ r(φ)² dφ = (1/16)(T + T³/3)（T = tan(θ/2)）。 -/
theorem integral_r_sq {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    ∫ φ in 0..θ, 1 / 2 * r φ ^ 2 = 1 / 16 * (tan (θ / 2) + tan (θ / 2) ^ 3 / 3) := by
  have hmem : ∀ φ ∈ uIcc 0 θ, φ ∈ Ico 0 π := fun φ hφ ↦ by
    rw [uIcc_of_le hθ.1.le] at hφ
    exact ⟨hφ.1, hφ.2.trans_lt hθ.2⟩
  have hd : ∀ φ ∈ uIcc 0 θ, HasDerivAt (fun φ ↦ 1 / 16 * (tan (φ / 2) + tan (φ / 2) ^ 3 / 3))
      (1 / 2 * r φ ^ 2) φ := fun φ hφ ↦ by
    have hc : cos (φ / 2) ≠ 0 := (cos_pos_of_mem_Ioo
      ⟨by linarith [(hmem φ hφ).1, pi_pos], by linarith [(hmem φ hφ).2]⟩).ne'
    have ht : HasDerivAt (fun φ ↦ tan (φ / 2)) (1 / cos (φ / 2) ^ 2 * (1 / 2)) φ :=
      HasDerivAt.comp (h₂ := tan) φ (hasDerivAt_tan hc) ((hasDerivAt_id' φ).div_const 2)
    refine ((ht.fun_add ((ht.fun_pow 3).div_const 3)).const_mul (1 / 16)).congr_deriv ?_
    have h2 : 1 + cos φ = 2 * cos (φ / 2) ^ 2 := by
      have := cos_two_mul (φ / 2)
      rw [mul_div_cancel₀ φ two_ne_zero] at this
      linarith
    rw [r, h2, tan_eq_sin_div_cos]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    field_simp
    linear_combination 16 * sin_sq_add_cos_sq (φ / 2)
  have hcont : ContinuousOn (fun φ ↦ 1 / 2 * r φ ^ 2) (uIcc 0 θ) := by
    unfold r
    exact continuousOn_const.mul ((continuousOn_const.div (by fun_prop) fun φ hφ ↦
      (mul_pos two_pos (one_add_cos_pos (hmem φ hφ))).ne').pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp

/-- t = π - θ とおくと，θ → π - 0 のとき t tan(θ/2) = t/tan(t/2) = 2cos(t/2)・(t/2)/sin(t/2) → 2。 -/
theorem tendsto_mul_tan : Tendsto (fun θ ↦ (π - θ) * tan (θ / 2)) (𝓝[<] π) (𝓝 2) := by
  have hhalf : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (half_pos ht).ne'
  have hcos : Tendsto (fun t ↦ 2 * cos (t / 2)) (𝓝[>] 0) (𝓝 2) := by
    have : Continuous fun t ↦ 2 * cos (t / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := (hcos.mul ((tendsto_sin_div_nhdsNE_zero.comp hhalf).inv₀ one_ne_zero)).comp
    tendsto_pi_sub
  rw [inv_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with θ hθ
  have hs : 0 < sin ((π - θ) / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1, pi_pos])
  have ht : tan (θ / 2) = cos ((π - θ) / 2) / sin ((π - θ) / 2) := by
    rw [show (π - θ) / 2 = π / 2 - θ / 2 by ring, cos_pi_div_two_sub, sin_pi_div_two_sub,
      tan_eq_sin_div_cos]
  have ht₀ : π - θ ≠ 0 := (sub_pos.2 hθ.2).ne'
  simp only [Function.comp_apply]
  rw [ht]
  field_simp

/-- (2) 別解（極座標の面積公式）：0 < θ < π の範囲で θ → π のとき，(π - θ)³S の極限は 1/6。
t = π - θ，T = tan(θ/2) とおくと t³S = (1/16)(t²・tT + (tT)³/3) → 8/48。 -/
theorem part2 {P : ℝ → Plane} (hP : ∀ θ ∈ Ioo 0 π, IsP θ (P θ)) :
    Tendsto (fun θ ↦ (π - θ) ^ 3 * S (P θ)) (𝓝[<] π) (𝓝 (1 / 6)) := by
  have hT := tendsto_mul_tan
  have ht := tendsto_nhds_of_tendsto_nhdsWithin tendsto_pi_sub
  have h := (((ht.pow 2).mul hT).add ((hT.pow 3).div_const 3)).const_mul (1 / 16)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with θ hθ
  rw [S_eq hθ (hP θ hθ), integral_r_sq hθ]
  ring

end Alt.PolarArea

end NyushiMath.Waseda.Y2026.Education.Problem04
