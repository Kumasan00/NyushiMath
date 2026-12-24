module

public import Mathlib
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.IntermediateValue
import NyushiMath.Lib.Triangle

/-!
# 慶應義塾大学 2025年度入試 商学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Commerce/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Commerce.Problem02

open Affine MeasureTheory Real

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 曲線 C₁: y = 1/x（x > 0）。 -/
def C₁ : Set Plane := {X | 0 < X 0 ∧ X 1 = 1 / X 0}

/-- 曲線 C₂: y = -1/x（x < 0）。 -/
def C₂ : Set Plane := {X | X 0 < 0 ∧ X 1 = -1 / X 0}

/-- 設定：P は C₁ 上の点，Q は C₂ 上の点で，OP ⊥ OQ（O は原点）。P の x 座標は a。 -/
def Setting (a : ℝ) (P Q : Plane) : Prop :=
  P ∈ C₁ ∧ Q ∈ C₂ ∧ inner ℝ (P -ᵥ 0) (Q -ᵥ 0) = 0 ∧ P 0 = a

/-- x 軸：原点 O と点 (1, 0) を通る直線。 -/
noncomputable def xAxis : AffineSubspace ℝ Plane := line[ℝ, 0, !₂[1, 0]]

/-- 直線 ℓ：線分 PQ の中点と O を通る直線（中点は O と異なる。`midpoint_ne_zero`）。 -/
noncomputable def ℓ (P Q : Plane) : AffineSubspace ℝ Plane := line[ℝ, midpoint ℝ P Q, 0]

/-- 直線 l の傾きが m：l はある実数 c について直線 y = mx + c。 -/
def HasSlope (l : AffineSubspace ℝ Plane) (m : ℝ) : Prop :=
  ∃ c : ℝ, (l : Set Plane) = {X | X 1 = m * X 0 + c}

/-- 方向ベクトルが u，v の 2 直線のなす角（0 以上 π/2 以下）：u，v のなす角 θ（0 ≦ θ ≦ π）を，
π/2 を超えるときは π - θ に折り返したもの。 -/
noncomputable def lineAngle (u v : Plane) : ℝ :=
  min (InnerProductGeometry.angle u v) (π - InnerProductGeometry.angle u v)

/-- 放物線 y = -x² + k。 -/
def parabola (k : ℝ) : Set Plane := {X | X 1 = -X 0 ^ 2 + k}

/-- どの a > 0 についても，設定をみたす点 P，Q が存在する。 -/
theorem exists_setting {a : ℝ} (ha : 0 < a) : ∃ P Q : Plane, Setting a P Q := by
  refine ⟨!₂[a, 1 / a], !₂[-1 / a, a], ⟨by simpa using ha, by simp⟩, ⟨?_, ?_⟩, ?_, by simp⟩
  · simpa [neg_div] using ha
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  · rw [vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, NyushiMath.vec_inner_fin_two]
    field_simp
    ring

/-- P(a, 1/a) とすると，OP ⊥ OQ より Q(-1/a, a)。 -/
theorem coords {a : ℝ} {P Q : Plane} (h : Setting a P Q) :
    0 < a ∧ P 0 = a ∧ P 1 = 1 / a ∧ Q 0 = -1 / a ∧ Q 1 = a := by
  obtain ⟨⟨hP0, hP1⟩, ⟨hQ0, hQ1⟩, hin, rfl⟩ := h
  rw [vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero, NyushiMath.inner_eq_fin_two, hP1, hQ1] at hin
  -- Q(b, -1/b) とおくと ab - 1/(ab) = 0，ab < 0 より ab = -1
  have hab : P 0 * Q 0 < 0 := mul_neg_of_pos_of_neg hP0 hQ0
  have hsq : (P 0 * Q 0) ^ 2 = 1 := by
    have := hP0.ne'
    have := hQ0.ne
    field_simp at hin
    linarith
  have hab' : P 0 * Q 0 = -1 := by nlinarith
  have hQ : Q 0 = -1 / P 0 := by
    rw [eq_div_iff hP0.ne']
    linarith
  refine ⟨hP0, rfl, hP1, hQ, ?_⟩
  rw [hQ1, div_eq_iff hQ0.ne, hab']

/-- 線分 PQ の中点は ((a - 1/a)/2, (a + 1/a)/2)。 -/
theorem midpoint_coords {a : ℝ} {P Q : Plane} (h : Setting a P Q) :
    midpoint ℝ P Q 0 = (a - 1 / a) / 2 ∧ midpoint ℝ P Q 1 = (a + 1 / a) / 2 := by
  obtain ⟨_, hP0, hP1, hQ0, hQ1⟩ := coords h
  simp only [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, invOf_eq_inv, hP0,
    hP1, hQ0, hQ1]
  constructor <;> ring

/-- 線分 PQ の中点は O と異なる（直線 ℓ が定まる）。 -/
theorem midpoint_ne_zero {a : ℝ} {P Q : Plane} (h : Setting a P Q) : midpoint ℝ P Q ≠ 0 := by
  intro h0
  have ha := (coords h).1
  have h1 := (midpoint_coords h).2
  rw [h0, PiLp.zero_apply] at h1
  have : 0 < (a + 1 / a) / 2 := by positivity
  linarith

/-- PQ と x 軸が平行になるのは a = 1 のときだけである（(イ) の仮定は a ≠ 1 のときにみたされる）。 -/
theorem parallel_xAxis_iff {a : ℝ} {P Q : Plane} (h : Setting a P Q) :
    line[ℝ, P, Q] ∥ xAxis ↔ a = 1 := by
  obtain ⟨ha, hP0, hP1, hQ0, hQ1⟩ := coords h
  rw [xAxis, AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev,
    vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub, sub_zero]
  constructor
  · -- 平行なら P と Q の y 座標が等しく，1/a = a
    intro hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (hv ▸ Submodule.mem_span_singleton_self (Q - P))
    have h1 := congrArg (fun X : Plane ↦ X 1) hc
    simp only [PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, mul_zero, hP1, hQ1] at h1
    field_simp at h1
    nlinarith
  · -- a = 1 なら P(1, 1)，Q(-1, 1)
    rintro rfl
    have : Q - P = (-2 : ℝ) • (!₂[1, 0] : Plane) := by
      rw [NyushiMath.vec_smul_fin_two, NyushiMath.eq_vec_iff_fin_two]
      constructor <;> simp only [PiLp.sub_apply, hP0, hP1, hQ0, hQ1] <;> norm_num
    rw [this]
    exact Submodule.span_singleton_smul_eq (by norm_num) _

/-- 直線 ℓ の方程式は (a² + 1)x = (a² - 1)y。 -/
theorem mem_ℓ_iff {a : ℝ} {P Q : Plane} (h : Setting a P Q) (X : Plane) :
    X ∈ (ℓ P Q : Set Plane) ↔ (a ^ 2 + 1) * X 0 = (a ^ 2 - 1) * X 1 := by
  have ha := (coords h).1
  obtain ⟨hM0, hM1⟩ := midpoint_coords h
  have hl := NyushiMath.line_eq_setOf_fin_two (a := a ^ 2 + 1) (b := -(a ^ 2 - 1)) (c := 0)
    (.inl (by positivity)) (midpoint_ne_zero h) (by rw [hM0, hM1]; field_simp; ring) (by simp)
  rw [ℓ, hl, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- a > 1 のとき，ℓ と C₁ の共有点は x² = (a² - 1)/(a² + 1) をみたす C₁ 上の点。 -/
theorem mem_ℓ_inter_iff {a : ℝ} {P Q R : Plane} (ha : 1 < a) (h : Setting a P Q) :
    R ∈ (ℓ P Q : Set Plane) ∩ C₁ ↔
      R 0 = √((a ^ 2 - 1) / (a ^ 2 + 1)) ∧ R 1 = 1 / R 0 := by
  have hpos : 0 < (a ^ 2 - 1) / (a ^ 2 + 1) := div_pos (by nlinarith) (by positivity)
  have key (hR0 : 0 < R 0) (hR1 : R 1 = 1 / R 0) :
      (a ^ 2 + 1) * R 0 = (a ^ 2 - 1) * R 1 ↔ (a ^ 2 - 1) / (a ^ 2 + 1) = R 0 ^ 2 := by
    rw [hR1, div_eq_iff (by positivity), mul_one_div, eq_div_iff hR0.ne', eq_comm]
    ring_nf
  rw [Set.mem_inter_iff, mem_ℓ_iff h]
  constructor
  · rintro ⟨hl, hR0, hR1⟩
    exact ⟨((sqrt_eq_iff_eq_sq hpos.le hR0.le).2 ((key hR0 hR1).1 hl)).symm, hR1⟩
  · rintro ⟨hR0, hR1⟩
    have hR0' : 0 < R 0 := hR0 ▸ sqrt_pos.2 hpos
    exact ⟨(key hR0' hR1).2 (by rw [hR0, sq_sqrt hpos.le]), hR0', hR1⟩

/-- a > 1 のとき，ℓ と C₁ の交点 R がただ 1 つ存在する。 -/
theorem existsUnique_R {a : ℝ} {P Q : Plane} (ha : 1 < a) (h : Setting a P Q) :
    ∃! R : Plane, R ∈ (ℓ P Q : Set Plane) ∩ C₁ := by
  simp only [mem_ℓ_inter_iff ha h]
  set x := √((a ^ 2 - 1) / (a ^ 2 + 1))
  refine ⟨!₂[x, 1 / x], by simp, fun R ⟨h0, h1⟩ ↦ ?_⟩
  exact NyushiMath.eq_vec_iff_fin_two.2 ⟨h0, by rw [h1, h0]⟩

/-- a > 1 で，OP と x 軸がなす角が 15° であるような設定が存在する。 -/
theorem exists_setting_lineAngle :
    ∃ (a : ℝ) (P Q : Plane), 1 < a ∧ Setting a P Q ∧
      lineAngle (P -ᵥ 0) !₂[1, 0] = π / 12 := by
  -- a = 2cos 15° とすると 1/a = 2sin 15° で，P は OP = 2，偏角 15° の点
  have hsc : 4 * (sin (π / 12) * cos (π / 12)) = 1 := by
    have := sin_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, sin_pi_div_six] at this
    linarith
  have hc : 1 / 2 < cos (π / 12) := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (by linarith [pi_pos])
  obtain ⟨P, Q, h⟩ := exists_setting (a := 2 * cos (π / 12)) (by linarith)
  refine ⟨_, P, Q, by linarith, h, ?_⟩
  obtain ⟨_, hP0, hP1, -, -⟩ := coords h
  have hP1' : P 1 = 2 * sin (π / 12) := by
    rw [hP1, div_eq_iff (by linarith)]
    linarith
  have hnorm : ‖P‖ = 2 := by
    rw [NyushiMath.norm_eq_fin_two, hP0, hP1', sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    linear_combination 4 * sin_sq_add_cos_sq (π / 12)
  have hang : InnerProductGeometry.angle P (!₂[1, 0] : Plane) = π / 12 := by
    rw [InnerProductGeometry.angle, NyushiMath.inner_eq_fin_two,
      NyushiMath.norm_eq_fin_two !₂[1, 0], hnorm, hP0]
    simp [arccos_cos (show 0 ≤ π / 12 by positivity) (by linarith [pi_pos])]
  rw [lineAngle, vsub_eq_sub, sub_zero, hang]
  exact min_eq_left (by linarith [pi_pos])

/-- (i) (ア) △OPQ の面積は (a² + 1/a²)/2，(イ) PQ と x 軸が平行でないとき，ℓ の傾きは
(a² + 1)/(a² - 1)。 -/
theorem part1 {a : ℝ} {P Q : Plane} (h : Setting a P Q) :
    (volume (convexHull ℝ {0, P, Q})).toReal = 1 / 2 * (a ^ 2 + 1 / a ^ 2) ∧
      (¬ line[ℝ, P, Q] ∥ xAxis → HasSlope (ℓ P Q) ((a ^ 2 + 1) / (a ^ 2 - 1))) := by
  obtain ⟨ha, hP0, hP1, hQ0, hQ1⟩ := coords h
  constructor
  · rw [NyushiMath.area_triangle_origin_fin_two, hP0, hP1, hQ0, hQ1, abs_of_pos]
    · ring
    · rw [show a * a - -1 / a * (1 / a) = a ^ 2 + (1 / a) ^ 2 by ring]
      positivity
  · intro hpar
    have ha1 : a ≠ 1 := fun h1 ↦ hpar ((parallel_xAxis_iff h).2 h1)
    have hne : a ^ 2 - 1 ≠ 0 := fun h0 ↦ ha1 (by nlinarith)
    refine ⟨0, Set.ext fun X ↦ ?_⟩
    rw [mem_ℓ_iff h, Set.mem_ofPred_eq, add_zero, div_mul_eq_mul_div, eq_div_iff hne, eq_comm,
      mul_comm (X 1)]

/-- OP と x 軸がなす角が θ のとき，P は OP の長さ r と偏角 θ で (r cos θ, r sin θ) と表される。 -/
theorem polar_of_lineAngle {a θ : ℝ} {P Q : Plane} (h : Setting a P Q)
    (hθ : lineAngle (P -ᵥ 0) !₂[1, 0] = θ) :
    ∃ r, 0 < r ∧ a = r * cos θ ∧ 1 / a = r * sin θ := by
  obtain ⟨ha, hP0, hP1, -, -⟩ := coords h
  have hr : 0 < ‖P‖ := by
    rw [norm_pos_iff]
    rintro rfl
    exact ha.ne hP0
  rw [lineAngle, vsub_eq_sub, sub_zero] at hθ
  set φ := InnerProductGeometry.angle P (!₂[1, 0] : Plane) with hφ
  have hφ0 : 0 ≤ φ := InnerProductGeometry.angle_nonneg _ _
  -- P の x 座標は正なので，偏角 φ は鋭角
  have hcos : a = ‖P‖ * cos φ := by
    have := InnerProductGeometry.cos_angle_mul_norm_mul_norm P (!₂[1, 0] : Plane)
    rw [NyushiMath.inner_eq_fin_two, NyushiMath.norm_eq_fin_two !₂[1, 0], hP0] at this
    simp at this
    linarith
  have hφ1 : φ < π / 2 := by
    by_contra! hcon
    have := cos_nonpos_of_pi_div_two_le_of_le hcon
      (by linarith [InnerProductGeometry.angle_le_pi P (!₂[1, 0] : Plane), pi_pos])
    have : 0 < cos φ := pos_of_mul_pos_right (hcos ▸ ha) hr.le
    linarith
  obtain rfl : φ = θ := by rw [← hθ, min_eq_left (by linarith)]
  refine ⟨‖P‖, hr, hcos, ?_⟩
  have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith)
  have hsq := NyushiMath.norm_sq_eq_fin_two P
  rw [hP0, hP1] at hsq
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [hcos] at hsq ⊢
  linear_combination -hsq - ‖P‖ ^ 2 * sin_sq_add_cos_sq φ

/-- tan 15° = tan(60° - 45°) = (√3 - 1)/(√3 + 1)。 -/
theorem tan_pi_div_twelve : tan (π / 12) = (√3 - 1) / (√3 + 1) := by
  rw [show π / 12 = π / 3 - π / 4 by ring, tan_eq_sin_div_cos, sin_sub, cos_sub, sin_pi_div_three,
    cos_pi_div_three, sin_pi_div_four, cos_pi_div_four]
  have : 0 < √3 := by positivity
  have : 1 / 2 * (√2 / 2) + √3 / 2 * (√2 / 2) ≠ 0 := by positivity
  field_simp
  ring

/-- OP と x 軸がなす角が 15° のとき，(OP の傾き) = 1/a² = tan 15° より a² = 2 + √3。 -/
theorem sq_eq_of_lineAngle {a : ℝ} {P Q : Plane} (h : Setting a P Q)
    (hθ : lineAngle (P -ᵥ 0) !₂[1, 0] = π / 12) : a ^ 2 = 2 + √3 := by
  obtain ⟨r, hr, hc, hs⟩ := polar_of_lineAngle h hθ
  have ha := (coords h).1
  have hcos : 0 < cos (π / 12) := pos_of_mul_pos_right (hc ▸ ha) hr.le
  have htan : 1 / a ^ 2 = tan (π / 12) := by
    rw [tan_eq_sin_div_cos, ← mul_div_mul_left (sin _) (cos _) hr.ne', ← hc, ← hs]
    field_simp
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  rw [tan_pi_div_twelve, div_eq_div_iff (by positivity) (by positivity)] at htan
  linear_combination (-(√3 + 1) / 2) * htan - (a ^ 2 - 1) / 2 * h3

/-- √(1/√3) = 3^(-1/4)。 -/
theorem sqrt_one_div_sqrt_three : √(1 / √3) = 3 ^ (-1 / 4 : ℝ) := by
  rw [one_div, ← rpow_neg_one, sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (by positivity),
    ← rpow_mul (by positivity)]
  norm_num

/-- (ii) a > 1 のとき，ℓ と C₁ の交点 R の x 座標は (ウ) √((a² - 1)/(a² + 1)) で，
OP と x 軸がなす角が 15° のときは (エ) 3^(-1/4)。 -/
theorem part2 {a : ℝ} {P Q R : Plane} (ha : 1 < a) (h : Setting a P Q)
    (hR : R ∈ (ℓ P Q : Set Plane) ∩ C₁) :
    R 0 = √((a ^ 2 - 1) / (a ^ 2 + 1)) ∧
      (lineAngle (P -ᵥ 0) !₂[1, 0] = π / 12 → R 0 = 3 ^ (-1 / 4 : ℝ)) := by
  have hR0 := ((mem_ℓ_inter_iff ha h).1 hR).1
  refine ⟨hR0, fun hθ ↦ ?_⟩
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  rw [hR0, sq_eq_of_lineAngle h hθ, ← sqrt_one_div_sqrt_three]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination h3

/-- y = -x² + k と C₁ の共有点の個数は，x > 0 における方程式 x³ - kx + 1 = 0 の解の個数。 -/
theorem encard_inter (k : ℝ) :
    (parabola k ∩ C₁).encard = {x ∈ Set.Ioi (0 : ℝ) | x ^ 3 - k * x + 1 = 0}.encard := by
  have himg : parabola k ∩ C₁ =
      (fun x ↦ !₂[x, 1 / x]) '' {x ∈ Set.Ioi (0 : ℝ) | x ^ 3 - k * x + 1 = 0} := by
    ext X
    constructor
    · rintro ⟨hX, hX0, hX1⟩
      refine ⟨X 0, ⟨hX0, ?_⟩, (NyushiMath.eq_vec_iff_fin_two.2 ⟨rfl, hX1⟩).symm⟩
      have h1 : -X 0 ^ 2 + k = 1 / X 0 := hX.symm.trans hX1
      rw [eq_div_iff hX0.ne'] at h1
      linarith
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      have hx : 0 < x := hx
      refine ⟨?_, by simpa using hx, by simp⟩
      change 1 / x = -x ^ 2 + k
      rw [div_eq_iff hx.ne']
      linarith
  rw [himg, Set.InjOn.encard_image]
  intro x _ y _ hxy
  exact (NyushiMath.vec_eq_iff_fin_two.1 hxy).1

/-- k > 0 のとき，f(x) = x³ - kx + 1 は 0 < x ≦ √(k/3) で減少し，x ≧ √(k/3) で増加する。 -/
theorem f_antitone_monotone {k c : ℝ} (hc : 0 < c) (hk : k = 3 * c ^ 2) :
    StrictAntiOn (fun x : ℝ ↦ x ^ 3 - k * x + 1) (Set.Ioi 0 ∩ Set.Iic c) ∧
      StrictMonoOn (fun x : ℝ ↦ x ^ 3 - k * x + 1) (Set.Ioi 0 ∩ Set.Ici c) := by
  have hd (x : ℝ) : deriv (fun x : ℝ ↦ x ^ 3 - k * x + 1) x = 3 * (x + c) * (x - c) := by
    have := (((hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul k)).add_const 1).deriv
    refine Eq.trans this ?_
    rw [hk]
    push_cast
    ring
  constructor
  · refine strictAntiOn_of_deriv_neg ((convex_Ioi 0).inter (convex_Iic c)) (by fun_prop) ?_
    intro x hx
    rw [interior_inter, interior_Ioi, interior_Iic] at hx
    rw [hd]
    exact mul_neg_of_pos_of_neg (by linarith [hx.1.out]) (by linarith [hx.2.out])
  · refine strictMonoOn_of_deriv_pos ((convex_Ioi 0).inter (convex_Ici c)) (by fun_prop) ?_
    intro x hx
    rw [interior_inter, interior_Ioi, interior_Ici] at hx
    rw [hd]
    exact mul_pos (by linarith [hx.1.out]) (by linarith [hx.2.out])

/-- k > 0 のとき，x > 0 で x³ - kx + 1 = 0 の解がただ 1 つなのは，最小値 f(√(k/3)) = 1 - 2(√(k/3))³
が 0 のとき。 -/
theorem encard_eq_one_iff_min {k c : ℝ} (hc : 0 < c) (hk : k = 3 * c ^ 2) :
    {x ∈ Set.Ioi (0 : ℝ) | x ^ 3 - k * x + 1 = 0}.encard = 1 ↔ c ^ 3 = 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := f_antitone_monotone hc hk
  have hfc : c ^ 3 - k * c + 1 = 1 - 2 * c ^ 3 := by rw [hk]; ring
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h
    have hxm : x ∈ {x ∈ Set.Ioi (0 : ℝ) | x ^ 3 - k * x + 1 = 0} := hx ▸ rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- 最小値が正なら解はない
      have hle : c ^ 3 - k * c + 1 ≤ x ^ 3 - k * x + 1 := by
        rcases eq_or_ne x c with rfl | hxc
        · exact le_rfl
        · exact (NyushiMath.lt_of_strictAntiOn_of_strictMonoOn h₁ h₂ hc hxm.1 hxc).le
      linarith [hxm.2]
    · -- 最小値が負なら解は 2 つ（1/k < √(k/3) < k + 1 で，両端の値は正）
      have hk0 : 0 < k := by rw [hk]; positivity
      have hkc : 1 < k * c := by rw [hk]; nlinarith
      obtain ⟨x₁, x₂, hx₁, hx₂, heq⟩ := NyushiMath.eq_pair_of_strictAntiOn_of_strictMonoOn
        Set.ordConnected_Ioi h₁ h₂ (by fun_prop) hc (k := 0) (u := 1 / k) (v := k + 1)
        (by linarith) (one_div_pos.2 hk0) (by rwa [div_lt_iff₀' hk0])
        (by
          simp only [mul_one_div_cancel hk0.ne']
          linarith [pow_pos (one_div_pos.2 hk0) 3])
        (by rw [Set.mem_Ioi]; linarith) (by nlinarith)
        (by nlinarith [pow_pos hk0 3, pow_pos hk0 2])
      rw [heq, Set.encard_pair (hx₁.trans hx₂).ne] at h
      norm_num at h
  · intro h
    have := NyushiMath.sep_eq_singleton_of_strictAntiOn_of_strictMonoOn h₁ h₂ hc
    simp only [show c ^ 3 - k * c + 1 = 0 by linarith] at this
    exact Set.encard_eq_one.2 ⟨c, this⟩

/-- c > 0，k = 3c² のとき，c³ = 1/2 となるのは k = 2^(-2/3)·3 のとき。 -/
theorem pow_three_eq_half_iff {k c : ℝ} (hc : 0 < c) (hk : k = 3 * c ^ 2) :
    c ^ 3 = 1 / 2 ↔ k = 2 ^ (-2 / 3 : ℝ) * 3 := by
  -- c₀ = 2^(-1/3) とおくと c₀³ = 1/2，c₀² = 2^(-2/3)
  have hc₀ : (0 : ℝ) < 2 ^ (-1 / 3 : ℝ) := by positivity
  have h3 : ((2 : ℝ) ^ (-1 / 3 : ℝ)) ^ 3 = 1 / 2 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num [rpow_neg_one]
  have h2 : ((2 : ℝ) ^ (-1 / 3 : ℝ)) ^ 2 = 2 ^ (-2 / 3 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  rw [← h3, ← h2, hk, pow_left_inj₀ hc.le hc₀.le (by norm_num), mul_comm,
    mul_left_inj' (by norm_num), pow_left_inj₀ hc.le hc₀.le (by norm_num)]

/-- (iii) (オ) 放物線 y = -x² + k と C₁ の共有点が 1 個になるのは，k = 2^(-2/3)·3 のとき。 -/
theorem part3 (k : ℝ) : (parabola k ∩ C₁).encard = 1 ↔ k = 2 ^ (-2 / 3 : ℝ) * 3 := by
  rw [encard_inter]
  rcases le_or_gt k 0 with hk | hk
  · -- k ≦ 0 なら x > 0 で x³ - kx + 1 > 0 なので共有点はない
    have hempty : {x ∈ Set.Ioi (0 : ℝ) | x ^ 3 - k * x + 1 = 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x ⟨hx, hfx⟩ ↦ ?_
      have hx : 0 < x := hx
      nlinarith [pow_pos hx 3, mul_nonneg (neg_nonneg.2 hk) hx.le]
    have hpos : (0 : ℝ) < 2 ^ (-2 / 3 : ℝ) * 3 := by positivity
    rw [hempty, Set.encard_empty]
    exact iff_of_false (by norm_num) (by linarith)
  · have hc : 0 < √(k / 3) := sqrt_pos.2 (by positivity)
    have hkc : k = 3 * √(k / 3) ^ 2 := by
      rw [sq_sqrt (by positivity)]
      ring
    rw [encard_eq_one_iff_min hc hkc, pow_three_eq_half_iff hc hkc]

/-! ### 別解 -/

namespace Alt.Bisector

/-- △OPQ は直角二等辺三角形で ℓ は ∠POQ を 2 等分する：OP が x 軸となす角を θ とすると，ℓ は
x 軸の正の向きから θ + 45° の方向の直線。 -/
theorem mul_cos_eq_mul_sin {a θ : ℝ} {P Q R : Plane} (h : Setting a P Q)
    (hθ : lineAngle (P -ᵥ 0) !₂[1, 0] = θ) (hR : R ∈ (ℓ P Q : Set Plane)) :
    R 1 * cos (θ + π / 4) = R 0 * sin (θ + π / 4) := by
  obtain ⟨r, hr, hc, hs⟩ := polar_of_lineAngle h hθ
  have ha := (coords h).1
  rw [mem_ℓ_iff h] at hR
  -- 両辺を a で割って r cos θ，r sin θ で表す
  have hR' : (a + 1 / a) * R 0 = (a - 1 / a) * R 1 := by
    field_simp
    linear_combination hR
  rw [hs, hc] at hR'
  have hR'' : (cos θ + sin θ) * R 0 = (cos θ - sin θ) * R 1 :=
    mul_left_cancel₀ hr.ne' (by linear_combination hR')
  rw [cos_add, sin_add, sin_pi_div_four, cos_pi_div_four]
  linear_combination (-√2 / 2) * hR''

/-- (ii) 別解（角の二等分線）：a > 1 のとき，ℓ と C₁ の交点 R の x 座標は
(ウ) √((a² - 1)/(a² + 1)) で，OP と x 軸がなす角が 15° のときは，ℓ の傾きが
tan(15° + 45°) = √3 であることから (エ) 3^(-1/4)。 -/
theorem part2 {a : ℝ} {P Q R : Plane} (ha : 1 < a) (h : Setting a P Q)
    (hR : R ∈ (ℓ P Q : Set Plane) ∩ C₁) :
    R 0 = √((a ^ 2 - 1) / (a ^ 2 + 1)) ∧
      (lineAngle (P -ᵥ 0) !₂[1, 0] = π / 12 → R 0 = 3 ^ (-1 / 4 : ℝ)) := by
  refine ⟨((mem_ℓ_inter_iff ha h).1 hR).1, fun hθ ↦ ?_⟩
  obtain ⟨hl, hR0, hR1⟩ := hR
  have hslope := mul_cos_eq_mul_sin h hθ hl
  rw [show π / 12 + π / 4 = π / 3 by ring, cos_pi_div_three, sin_pi_div_three, hR1] at hslope
  have h30 : 0 < √3 := by positivity
  rw [← sqrt_one_div_sqrt_three, eq_comm, sqrt_eq_iff_eq_sq (by positivity) hR0.le,
    div_eq_iff h30.ne']
  field_simp at hslope
  linarith

end Alt.Bisector

namespace Alt.DoubleAngle

/-- OP と x 軸がなす角が θ のとき，1/a² = tan θ より
(a² - 1)/(a² + 1) = (cos θ - sin θ)/(cos θ + sin θ) = cos 2θ/(1 + sin 2θ)。 -/
theorem ratio_eq {a θ : ℝ} {P Q : Plane} (h : Setting a P Q)
    (hθ : lineAngle (P -ᵥ 0) !₂[1, 0] = θ) :
    (a ^ 2 - 1) / (a ^ 2 + 1) = cos (2 * θ) / (1 + sin (2 * θ)) := by
  obtain ⟨r, hr, hc, hs⟩ := polar_of_lineAngle h hθ
  have ha := (coords h).1
  have hcos : 0 < cos θ := pos_of_mul_pos_right (hc ▸ ha) hr.le
  have hsin : 0 < sin θ := pos_of_mul_pos_right (hs ▸ one_div_pos.2 ha) hr.le
  have hsq : a ^ 2 * sin θ = cos θ := by
    refine mul_left_cancel₀ hr.ne' ?_
    rw [← hc, mul_left_comm, ← hs]
    field_simp
  have h2 : 1 + sin (2 * θ) = (cos θ + sin θ) ^ 2 := by
    rw [sin_two_mul]
    linear_combination -sin_sq_add_cos_sq θ
  rw [h2, cos_two_mul', div_eq_div_iff (by positivity) (by positivity)]
  linear_combination 2 * (cos θ + sin θ) * hsq

/-- (ii) 別解（2倍角の公式）：a > 1 のとき，ℓ と C₁ の交点 R の x 座標は
(ウ) √((a² - 1)/(a² + 1)) で，OP と x 軸がなす角が 15° のときは，
(a² - 1)/(a² + 1) = cos 30°/(1 + sin 30°) = 1/√3 より (エ) 3^(-1/4)。 -/
theorem part2 {a : ℝ} {P Q R : Plane} (ha : 1 < a) (h : Setting a P Q)
    (hR : R ∈ (ℓ P Q : Set Plane) ∩ C₁) :
    R 0 = √((a ^ 2 - 1) / (a ^ 2 + 1)) ∧
      (lineAngle (P -ᵥ 0) !₂[1, 0] = π / 12 → R 0 = 3 ^ (-1 / 4 : ℝ)) := by
  have hR0 := ((mem_ℓ_inter_iff ha h).1 hR).1
  refine ⟨hR0, fun hθ ↦ ?_⟩
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  rw [hR0, ratio_eq h hθ, show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six, sin_pi_div_six,
    ← sqrt_one_div_sqrt_three]
  congr 1
  rw [div_eq_div_iff (by norm_num) h30.ne']
  linear_combination h3 / 2

end Alt.DoubleAngle

namespace Alt.Separation

/-- 定数分離：x > 0 で x³ - kx + 1 = 0 は x² + 1/x = k と同値。 -/
theorem sep_eq (k : ℝ) : {x ∈ Set.Ioi (0 : ℝ) | x ^ 3 - k * x + 1 = 0} =
    {x ∈ Set.Ioi (0 : ℝ) | x ^ 2 + 1 / x = k} := by
  ext x
  refine and_congr_right fun hx ↦ ?_
  have hx : 0 < x := hx
  rw [show x ^ 2 + 1 / x = (x ^ 3 + 1) / x by field_simp, div_eq_iff hx.ne']
  constructor <;> intro h <;> linarith

/-- c > 0，c³ = 1/2 のとき，g(x) = x² + 1/x は 0 < x ≦ c で減少し，x ≧ c で増加する。 -/
theorem g_antitone_monotone {c : ℝ} (hc : 0 < c) (hc3 : c ^ 3 = 1 / 2) :
    StrictAntiOn (fun x : ℝ ↦ x ^ 2 + 1 / x) (Set.Ioi 0 ∩ Set.Iic c) ∧
      StrictMonoOn (fun x : ℝ ↦ x ^ 2 + 1 / x) (Set.Ioi 0 ∩ Set.Ici c) := by
  have hd {x : ℝ} (hx : 0 < x) :
      deriv (fun x : ℝ ↦ x ^ 2 + 1 / x) x = 2 * (x ^ 3 - c ^ 3) / x ^ 2 := by
    simp only [one_div]
    refine Eq.trans ((hasDerivAt_pow 2 x).add (hasDerivAt_inv hx.ne')).deriv ?_
    rw [hc3]
    field_simp
    push_cast
    ring
  have hcont (s : Set ℝ) : ContinuousOn (fun x : ℝ ↦ x ^ 2 + 1 / x) (Set.Ioi 0 ∩ s) :=
    (continuousOn_pow 2).add (continuousOn_const.div continuousOn_id fun x hx ↦ hx.1.out.ne')
  constructor
  · refine strictAntiOn_of_deriv_neg ((convex_Ioi 0).inter (convex_Iic c)) (hcont _) ?_
    intro x hx
    rw [interior_inter, interior_Ioi, interior_Iic] at hx
    have hx0 : 0 < x := hx.1
    rw [hd hx0]
    have := pow_lt_pow_left₀ hx.2.out hx0.le (n := 3) (by norm_num)
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  · refine strictMonoOn_of_deriv_pos ((convex_Ioi 0).inter (convex_Ici c)) (hcont _) ?_
    intro x hx
    rw [interior_inter, interior_Ioi, interior_Ici] at hx
    have hx0 : 0 < x := hx.1
    rw [hd hx0]
    have := pow_lt_pow_left₀ hx.2.out hc.le (n := 3) (by norm_num)
    exact div_pos (by linarith) (by positivity)

/-- (iii) (オ) 別解（定数分離）：共有点の個数は，y = x² + 1/x（x > 0）のグラフと直線 y = k の共有点の
個数に等しく，1 個になるのは k が最小値 2^(-2/3)·3 のとき。 -/
theorem part3 (k : ℝ) : (parabola k ∩ C₁).encard = 1 ↔ k = 2 ^ (-2 / 3 : ℝ) * 3 := by
  -- 最小値をとる点 c：c³ = 1/2，最小値は c² + 1/c = 3c²
  obtain ⟨c, hc, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 3 = 1 / 2 :=
    ⟨(1 / 2) ^ (1 / 3 : ℝ), by positivity, by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]
      norm_num⟩
  have hinv : 1 / c = 2 * c ^ 2 := by
    rw [div_eq_iff hc.ne']
    linarith
  have hgc : c ^ 2 + 1 / c = 3 * c ^ 2 := by rw [hinv]; ring
  obtain ⟨h₁, h₂⟩ := g_antitone_monotone hc hc3
  rw [encard_inter, sep_eq, ← (pow_three_eq_half_iff hc rfl).1 hc3, ← hgc]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Set.encard_eq_one.1 h
    have hxm : x ∈ {x ∈ Set.Ioi (0 : ℝ) | x ^ 2 + 1 / x = k} := hx ▸ rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- k が最小値より小さければ共有点はない
      have hle : c ^ 2 + 1 / c ≤ x ^ 2 + 1 / x := by
        rcases eq_or_ne x c with rfl | hxc
        · exact le_rfl
        · exact (NyushiMath.lt_of_strictAntiOn_of_strictMonoOn h₁ h₂ hc hxm.1 hxc).le
      linarith [hxm.2]
    · -- k が最小値より大きければ共有点は 2 個（1/k < c < k + 1 で，両端の値は k より大きい）
      have hkc : 1 / c < k := by linarith [pow_pos hc 2]
      have hk0 : 0 < k := (one_div_pos.2 hc).trans hkc
      have hc1 : c < 1 := by
        by_contra! hcon
        linarith [one_le_pow₀ hcon (n := 3)]
      obtain ⟨x₁, x₂, hx₁, hx₂, heq⟩ := NyushiMath.eq_pair_of_strictAntiOn_of_strictMonoOn
        Set.ordConnected_Ioi h₁ h₂
        ((continuousOn_pow 2).add (continuousOn_const.div continuousOn_id fun x hx ↦ hx.out.ne'))
        hc (u := 1 / k) (v := k + 1) hgt (one_div_pos.2 hk0) ((one_div_lt hc hk0).1 hkc)
        (by
          simp only [one_div_one_div]
          linarith [pow_pos (one_div_pos.2 hk0) 2])
        (by rw [Set.mem_Ioi]; linarith) (by linarith)
        (by
          have : 0 < 1 / (k + 1) := by positivity
          nlinarith)
      rw [heq, Set.encard_pair (hx₁.trans hx₂).ne] at h
      norm_num at h
  · rintro rfl
    exact Set.encard_eq_one.2
      ⟨c, NyushiMath.sep_eq_singleton_of_strictAntiOn_of_strictMonoOn h₁ h₂ hc⟩

end Alt.Separation

namespace Alt.Factorization

/-- t > 0 が x³ - kx + 1 = 0 の解のとき，x³ - kx + 1 = (x - t)(x² + tx - 1/t) と因数分解でき，
x² + tx - 1/t = 0 は 2 解の積が負なので，正の解をただ 1 つもつ。 -/
theorem exists_pos_root {t : ℝ} (ht : 0 < t) : ∃ s : ℝ, 0 < s ∧ s ^ 2 + t * s - 1 / t = 0 := by
  have hD : 0 < 1 / t := one_div_pos.2 ht
  have hsq : √(t ^ 2 + 4 * (1 / t)) ^ 2 = t ^ 2 + 4 * (1 / t) := sq_sqrt (by positivity)
  have hlt : t < √(t ^ 2 + 4 * (1 / t)) := lt_sqrt_of_sq_lt (by linarith)
  exact ⟨(√(t ^ 2 + 4 * (1 / t)) - t) / 2, by linarith, by linear_combination hsq / 4⟩

/-- t > 0 が x³ - kx + 1 = 0 のただ 1 つの正の解であるのは，t が重解，すなわち
x² + tx - 1/t = 0 も t を解にもつ（t³ = 1/2 の）とき。 -/
theorem unique_iff {k t : ℝ} (ht : 0 < t) (hft : t ^ 3 - k * t + 1 = 0) :
    (∀ x, 0 < x → x ^ 3 - k * x + 1 = 0 → x = t) ↔ t ^ 3 = 1 / 2 := by
  have hk : k = t ^ 2 + 1 / t := by
    field_simp
    linarith
  have hfac (x : ℝ) : x ^ 3 - k * x + 1 = (x - t) * (x ^ 2 + t * x - 1 / t) := by
    rw [hk]
    field_simp
    ring
  constructor
  · intro h
    obtain ⟨s, hs, hs0⟩ := exists_pos_root ht
    obtain rfl := h s hs (by rw [hfac, hs0, mul_zero])
    field_simp at hs0
    linarith
  · intro h3 x hx hfx
    have hinv : 1 / t = 2 * t ^ 2 := by
      rw [div_eq_iff ht.ne']
      linarith
    -- t³ = 1/2 なら x² + tx - 1/t = (x - t)(x + 2t)
    rw [hfac, hinv, show (x - t) * (x ^ 2 + t * x - 2 * t ^ 2) = (x - t) ^ 2 * (x + 2 * t) by ring]
      at hfx
    have := (mul_eq_zero.1 hfx).resolve_right (by positivity)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

/-- (iii) (オ) 別解（因数分解）：共有点の x 座標 t で x³ - kx + 1 を因数分解すると，共有点が 1 個に
なるのは t が重解のときで，t³ = 1/2 より k = 3t² = 2^(-2/3)·3。 -/
theorem part3 (k : ℝ) : (parabola k ∩ C₁).encard = 1 ↔ k = 2 ^ (-2 / 3 : ℝ) * 3 := by
  rw [encard_inter, Set.encard_eq_one]
  constructor
  · rintro ⟨t, heq⟩
    obtain ⟨ht, hft⟩ : t ∈ {x ∈ Set.Ioi (0 : ℝ) | x ^ 3 - k * x + 1 = 0} := heq ▸ rfl
    have ht : 0 < t := ht
    have h3 : t ^ 3 = 1 / 2 := (unique_iff ht hft).1 fun x hx hfx ↦ by
      have : x ∈ ({t} : Set ℝ) := heq ▸ ⟨hx, hfx⟩
      exact this
    exact (pow_three_eq_half_iff ht (mul_right_cancel₀ ht.ne' (by linarith))).1 h3
  · intro hk
    have hk0 : 0 < k := by rw [hk]; positivity
    have ht : 0 < √(k / 3) := sqrt_pos.2 (by positivity)
    have hkt : k = 3 * √(k / 3) ^ 2 := by
      rw [sq_sqrt (by positivity)]
      ring
    set t := √(k / 3)
    have h3 := (pow_three_eq_half_iff ht hkt).2 hk
    have hft : t ^ 3 - k * t + 1 = 0 := by
      rw [hkt]
      linarith
    refine ⟨t, Set.ext fun x ↦ ⟨fun ⟨hx, hfx⟩ ↦ (unique_iff ht hft).2 h3 x hx hfx, ?_⟩⟩
    rintro rfl
    exact ⟨ht, hft⟩

end Alt.Factorization

end NyushiMath.Keio.Y2025.Commerce.Problem02
