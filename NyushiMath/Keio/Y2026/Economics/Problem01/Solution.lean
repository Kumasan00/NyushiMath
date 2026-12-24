module

public import Mathlib
import NyushiMath.Lib.Angle
import NyushiMath.Lib.Circle
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.Triangle

/-!
# 慶應義塾大学 2026年度入試 経済学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Economics/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Economics.Problem01

open EuclideanGeometry Real

/-! ### (1) -/

/-- α，β の条件：α² + β² = 19，α⁴ + β⁴ = 343，0 < α < β。 -/
def Cond (α β : ℝ) : Prop := α ^ 2 + β ^ 2 = 19 ∧ α ^ 4 + β ^ 4 = 343 ∧ 0 < α ∧ α < β

/-- 条件を満たす α，β が存在する：α = (5 - √13)/2，β = (5 + √13)/2。 -/
theorem exists_cond : ∃ α β, Cond α β := by
  have h : √13 ^ 2 = 13 := sq_sqrt (by norm_num)
  have h₀ : 0 < √13 := sqrt_pos.2 (by norm_num)
  have h₅ : √13 < 5 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨(5 - √13) / 2, (5 + √13) / 2, ?_, ?_, by linarith, by linarith⟩
  · linear_combination h / 2
  · linear_combination (√13 ^ 2 + 163) / 8 * h

/-- αβ = 3：2(αβ)² = (α² + β²)² - (α⁴ + β⁴) = 19² - 343 = 18 と αβ > 0 による。 -/
theorem mul_eq {α β : ℝ} (h : Cond α β) : α * β = 3 := by
  obtain ⟨h₂, h₄, hα, hαβ⟩ := h
  have hpos : 0 < α * β := mul_pos hα (hα.trans hαβ)
  rw [← sq_eq_sq₀ hpos.le (by norm_num)]
  linear_combination (α ^ 2 + β ^ 2 + 19) / 2 * h₂ - h₄ / 2

/-- α + β = 5：(α + β)² = 19 + 2·3 = 25 と α + β > 0 による。 -/
theorem add_eq {α β : ℝ} (h : Cond α β) : α + β = 5 := by
  have hm := mul_eq h
  obtain ⟨h₂, _, hα, hαβ⟩ := h
  rw [← sq_eq_sq₀ (by linarith) (by norm_num)]
  linear_combination h₂ + 2 * hm

/-- β - α = √13：(β - α)² = 19 - 2·3 = 13 と β > α による。 -/
theorem sub_eq {α β : ℝ} (h : Cond α β) : β - α = √13 := by
  have hm := mul_eq h
  obtain ⟨h₂, _, _, hαβ⟩ := h
  rw [← sq_eq_sq₀ (by linarith) (sqrt_nonneg _), sq_sqrt (by norm_num)]
  linear_combination h₂ - 2 * hm

/-- 定積分は (β⁴ - α⁴)/19 + (β³ + α³)/10 - (8/5)(β + α)。 -/
theorem integral_eq (α β : ℝ) :
    ∫ x in (-α)..β, (4 / 19 * x ^ 3 + 3 / 10 * x ^ 2 - 8 / 5) =
      (β ^ 4 - α ^ 4) / 19 + (β ^ 3 + α ^ 3) / 10 - 8 / 5 * (β + α) := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f MeasureTheory.volume (-α) β :=
    hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- (1) (1) αβ = 3，(2) α + β = 5，(3)(4) α³ + β³ = 80，(5)～(7) 定積分は 5√13。 -/
theorem part1 {α β : ℝ} (h : Cond α β) :
    α * β = 3 ∧ α + β = 5 ∧ α ^ 3 + β ^ 3 = 80 ∧
      ∫ x in (-α)..β, (4 / 19 * x ^ 3 + 3 / 10 * x ^ 2 - 8 / 5) = 5 * √13 := by
  have hm := mul_eq h
  have ha := add_eq h
  have hs := sub_eq h
  -- α³ + β³ = (α + β)³ - 3αβ(α + β) = 125 - 45 = 80。
  have h₃ : α ^ 3 + β ^ 3 = 80 := by
    rw [show α ^ 3 + β ^ 3 = (α + β) ^ 3 - 3 * (α * β) * (α + β) by ring, ha, hm]
    norm_num
  refine ⟨hm, ha, h₃, ?_⟩
  -- β⁴ - α⁴ = (β - α)(β + α)(α² + β²) = √13·5·19。
  have h₄ : β ^ 4 - α ^ 4 = √13 * 5 * 19 := by
    rw [← h.1, ← ha, ← hs]
    ring
  rw [integral_eq, h₄, add_comm (β ^ 3), h₃, add_comm β, ha]
  ring

/-! ### (2) -/

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 A(-√3, 0)，B(√3, 0)，C(1, 3)，D(-2, 3)，E(-2, 0)。 -/
noncomputable def A : Plane := !₂[-√3, 0]
@[inherit_doc A] noncomputable def B : Plane := !₂[√3, 0]
@[inherit_doc A] noncomputable def C : Plane := !₂[1, 3]
@[inherit_doc A] noncomputable def D : Plane := !₂[-2, 3]
@[inherit_doc A] noncomputable def E : Plane := !₂[-2, 0]

/-- 円の条件：2点 A，B を通り，直線 CD に接する（直線 CD との共有点がただ1つ）。 -/
def IsCircle (S : Sphere Plane) : Prop :=
  A ∈ S ∧ B ∈ S ∧ ((line[ℝ, C, D] : Set Plane) ∩ S).encard = 1

/-- 条件を満たす円が存在する：中心 (0, 1)，半径 2 の円。 -/
theorem exists_isCircle : ∃ S, IsCircle S := by
  have h : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hCD : C ≠ D := NyushiMath.vec_eq_iff_fin_two.not.2 (by norm_num)
  refine ⟨⟨!₂[0, 1], 2⟩, ?_, ?_, ?_⟩
  · rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num), NyushiMath.dist_sq_eq_fin_two]
    norm_num [A, h]
  · rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num), NyushiMath.dist_sq_eq_fin_two]
    norm_num [B, h]
  · rw [NyushiMath.encard_inter_affineSpan_pair_eq_one_iff _ hCD]
    norm_num [C, D]

/-- 点 P の条件を満たす点全体：△CDE の3辺 CD，DE，EC のいずれかの上にあり，∠APB = 60° を満たす。 -/
def points : Set Plane :=
  {P | P ∈ segment ℝ C D ∪ segment ℝ D E ∪ segment ℝ E C ∧ ∠ A P B = π / 3}

/-- 2点 A，B を通る円の中心は y 軸（線分 AB の垂直二等分線）上にある。 -/
theorem center_zero_eq_zero {Q : Plane} (h : dist A Q = dist B Q) : Q 0 = 0 := by
  have h' := congrArg (· ^ 2) h
  simp only [NyushiMath.dist_sq_eq_fin_two, A, B, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h'
  have h₃ : 0 < √3 := sqrt_pos.2 (by norm_num)
  have : √3 * Q 0 = 0 := by linear_combination h' / 4
  exact (mul_eq_zero.1 this).resolve_left h₃.ne'

/-- 2点 A，B を通る円の中心を (0, t)，半径を r とすると r² = 3 + t²。 -/
theorem radius_sq_eq {Q : Plane} {r : ℝ} (hA : dist A Q = r) (hB : dist B Q = r) :
    r ^ 2 = 3 + Q 1 ^ 2 := by
  have h₀ := center_zero_eq_zero (hA.trans hB.symm)
  have h : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [← hB, NyushiMath.dist_sq_eq_fin_two, h₀]
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination h

/-- 円が直線 CD：y = 3 に接するとき，半径は中心と直線 CD の距離 |t - 3|。 -/
theorem radius_eq_of_isCircle {S : Sphere Plane} (hS : IsCircle S) :
    S.radius = |S.center 1 - 3| := by
  have hCD : C ≠ D := NyushiMath.vec_eq_iff_fin_two.not.2 (by norm_num)
  have h := (NyushiMath.encard_inter_affineSpan_pair_eq_one_iff S hCD).1 hS.2.2
  rw [← h]
  simp only [C, D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show ((-2 : ℝ) - 1) ^ 2 + (3 - 3) ^ 2 = 3 ^ 2 by norm_num, sqrt_sq (by norm_num),
    show (3 - 3 : ℝ) * (S.center 0 - 1) - (-2 - 1) * (S.center 1 - 3) = 3 * (S.center 1 - 3) by
      ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), mul_div_cancel_left₀ _ (by norm_num)]

/-- 中心が (0, 1) で A，B を通る円の方程式は x² + (y - 1)² = 4。 -/
theorem sphere_eq {S : Sphere Plane} (hA : A ∈ S) (hB : B ∈ S) (h₁ : S.center 1 = 1) :
    (S : Set Plane) = {X | X 0 ^ 2 + (X 1 - 1) ^ 2 = 4} := by
  rw [mem_sphere] at hA hB
  have h₀ := center_zero_eq_zero (hA.trans hB.symm)
  have hr := radius_sq_eq hA hB
  ext X
  rw [Metric.mem_sphere, ← sq_eq_sq₀ dist_nonneg (hA ▸ dist_nonneg), hr,
    NyushiMath.dist_sq_eq_fin_two, h₀, h₁, sub_zero, Set.mem_ofPred_eq]
  norm_num

/-- (2) (8)～(10) 2点 A，B を通り，直線 CD に接する円の方程式は x² + (y - 1)² = 4
（(8) = 0，(9) = 1，(10) = 4）。 -/
theorem part2_1 {S : Sphere Plane} (hS : IsCircle S) :
    (S : Set Plane) = {X | X 0 ^ 2 + (X 1 - 1) ^ 2 = 4} := by
  -- 3 + t² = (t - 3)² より t = 1。
  have h := radius_sq_eq (mem_sphere.1 hS.1) (mem_sphere.1 hS.2.1)
  rw [radius_eq_of_isCircle hS, sq_abs] at h
  exact sphere_eq hS.1 hS.2.1 (by linarith)

/-- △CDE の辺上の点の座標：CD は y = 3（-2 ≦ x ≦ 1），DE は x = -2（0 ≦ y ≦ 3），
EC は y = x + 2（-2 ≦ x ≦ 1）。 -/
theorem mem_sides_iff (P : Plane) :
    P ∈ segment ℝ C D ∪ segment ℝ D E ∪ segment ℝ E C ↔
      (P 1 = 3 ∧ -2 ≤ P 0 ∧ P 0 ≤ 1) ∨ (P 0 = -2 ∧ 0 ≤ P 1 ∧ P 1 ≤ 3) ∨
        (P 1 = P 0 + 2 ∧ -2 ≤ P 0 ∧ P 0 ≤ 1) := by
  have key (a b c d : ℝ) : P ∈ segment ℝ (!₂[a, b] : Plane) !₂[c, d] ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ P 0 = (1 - t) * a + t * c ∧ P 1 = (1 - t) * b + t * d := by
    simp only [segment_eq_image, Set.mem_image, Set.mem_Icc, NyushiMath.vec_smul_fin_two,
      NyushiMath.vec_add_fin_two, and_assoc, eq_comm (b := P), NyushiMath.eq_vec_iff_fin_two]
  rw [Set.mem_union, Set.mem_union, or_assoc, C, D, E, key, key, key]
  refine or_congr ⟨?_, ?_⟩ (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hy, h₀, h₁⟩
    exact ⟨(1 - P 0) / 3, by linarith, by linarith, by ring, by linarith⟩
  · rintro ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, h₀, h₁⟩
    exact ⟨(3 - P 1) / 3, by linarith, by linarith, by linarith, by ring⟩
  · rintro ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hy, h₀, h₁⟩
    exact ⟨(P 0 + 2) / 3, by linarith, by linarith, by ring, by linarith⟩

/-- △CDE の辺上では y ≧ 0。 -/
theorem nonneg_of_mem_sides {P : Plane}
    (hP : P ∈ segment ℝ C D ∪ segment ℝ D E ∪ segment ℝ E C) : 0 ≤ P 1 := by
  rcases (mem_sides_iff P).1 hP with h | h | h <;> linarith [h.1, h.2.1]

/-- PA·PB cos∠APB = PA→·PB→ = x² + y² - 3。 -/
theorem cos_angle_mul (P : Plane) :
    cos (∠ A P B) * (dist P A * dist P B) = P 0 ^ 2 + P 1 ^ 2 - 3 := by
  have h : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  rw [NyushiMath.cos_angle_mul_dist_mul_dist_fin_two]
  simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination -h

/-- y > 0 のとき，A，P，B は三角形をなす。 -/
theorem affineIndependent {P : Plane} (hy : 0 < P 1) : AffineIndependent ℝ ![A, P, B] := by
  have h₃ : 0 < √3 := sqrt_pos.2 (by norm_num)
  rw [NyushiMath.affineIndependent_iff_cross_ne_zero_fin_two]
  simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have : 0 < √3 * P 1 := mul_pos h₃ hy
  linarith

/-- 正弦定理：y > 0 で，A，P，B を通る円の半径が r のとき，2r sin∠APB = AB = 2√3。 -/
theorem two_mul_radius_mul_sin {P Q : Plane} {r : ℝ} (hy : 0 < P 1) (hA : dist A Q = r)
    (hP : dist P Q = r) (hB : dist B Q = r) : 2 * r * sin (∠ A P B) = 2 * √3 := by
  let T : Affine.Triangle ℝ Plane := ⟨![A, P, B], affineIndependent hy⟩
  have hr : r = T.circumradius := by
    refine T.eq_circumradius_of_dist_eq (p := Q) ?_ fun i ↦ ?_
    · rw [T.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)]
      trivial
    · fin_cases i <;> assumption
  have hs : dist A B / sin (∠ A P B) = 2 * T.circumradius :=
    T.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
  have hsin : 0 < sin (∠ A P B) :=
    sin_pos_of_not_collinear (affineIndependent_iff_not_collinear_set.1 T.independent)
  rw [hr, ← hs, div_mul_cancel₀ _ hsin.ne', A, B, NyushiMath.vec_dist_fin_two,
    show (-√3 - √3) ^ 2 + (0 - 0) ^ 2 = (2 * √3) ^ 2 by ring, sqrt_sq (by positivity)]

/-- y > 0 で ∠APB = 60° ならば，P は円 x² + (y - 1)² = 4 の上にある。△APB の外接円の半径は
正弦定理により 2√3/(2 sin 60°) = 2 で，中心は (0, 1) か (0, -1)。(0, -1) なら ∠APB は鈍角になる。 -/
theorem mem_circle_of_angle {P : Plane} (hy : 0 < P 1) (h : ∠ A P B = π / 3) :
    P 0 ^ 2 + (P 1 - 1) ^ 2 = 4 := by
  have h₃ : 0 < √3 := sqrt_pos.2 (by norm_num)
  -- 外接円の中心を Q，半径を r とする。
  obtain ⟨Q, r, hA, hP, hB⟩ : ∃ Q r, dist A Q = r ∧ dist P Q = r ∧ dist B Q = r :=
    let T : Affine.Triangle ℝ Plane := ⟨![A, P, B], affineIndependent hy⟩
    ⟨T.circumcenter, T.circumradius, T.dist_circumcenter_eq_circumradius 0,
      T.dist_circumcenter_eq_circumradius 1, T.dist_circumcenter_eq_circumradius 2⟩
  have hr : r = 2 := by
    have hs := two_mul_radius_mul_sin hy hA hP hB
    rw [h, sin_pi_div_three] at hs
    exact mul_right_cancel₀ h₃.ne' (by linear_combination hs)
  have hQ₀ := center_zero_eq_zero (hA.trans hB.symm)
  have hQ₁ := radius_sq_eq hA hB
  have hPQ : P 0 ^ 2 + (P 1 - Q 1) ^ 2 = 4 := by
    have := NyushiMath.dist_sq_eq_fin_two P Q
    rw [hP, hr, hQ₀] at this
    linarith
  rw [hr] at hQ₁
  have hQ : (Q 1 - 1) * (Q 1 + 1) = 0 := by linear_combination -hQ₁
  rcases mul_eq_zero.1 hQ with hQ | hQ
  · rwa [sub_eq_zero.1 hQ] at hPQ
  -- 中心が (0, -1) のとき x² + y² - 3 = -2y < 0 で，cos 60° > 0 に反する。
  · exfalso
    have hc := cos_angle_mul P
    rw [h, cos_pi_div_three] at hc
    have : 0 ≤ 1 / 2 * (dist P A * dist P B) := by positivity
    rw [eq_neg_of_add_eq_zero_left hQ] at hPQ
    nlinarith

/-- P が円 x² + (y - 1)² = 4 の y > 0 の部分にあるならば ∠APB = 60°。正弦定理により
sin∠APB = √3/2 で，PA→·PB→ = x² + y² - 3 = 2y > 0 より ∠APB は鋭角。 -/
theorem angle_of_mem_circle {P : Plane} (hy : 0 < P 1) (h : P 0 ^ 2 + (P 1 - 1) ^ 2 = 4) :
    ∠ A P B = π / 3 := by
  have h₃ : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hd {X : Plane} (hX : X 0 ^ 2 + (X 1 - 1) ^ 2 = 4) : dist X !₂[0, 1] = 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (by norm_num), NyushiMath.dist_sq_eq_fin_two]
    norm_num [hX]
  have hs := two_mul_radius_mul_sin hy (hd (X := A) (by norm_num [A, h₃])) (hd h)
    (hd (X := B) (by norm_num [B, h₃]))
  have hcos : 0 < cos (∠ A P B) := by
    have hc := cos_angle_mul P
    exact pos_of_mul_pos_left (by rw [hc]; linarith) (by positivity)
  have hlt : ∠ A P B < π / 2 := by
    by_contra! hge
    exact hcos.not_ge (cos_nonpos_of_pi_div_two_le_of_le hge
      ((angle_le_pi _ _ _).trans (by linarith [pi_pos])))
  refine injOn_sin ⟨by linarith [pi_pos, angle_nonneg A P B], hlt.le⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_
  rw [sin_pi_div_three]
  linarith

/-- △CDE の辺上に点 A，B はない（A，B の y 座標は 0 で，辺上で y = 0 となるのは E だけ）。 -/
theorem ne_of_mem_sides {P : Plane}
    (hP : P ∈ segment ℝ C D ∪ segment ℝ D E ∪ segment ℝ E C) : P ≠ A ∧ P ≠ B := by
  have h₂ : √3 < 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h₃ : 0 < √3 := sqrt_pos.2 (by norm_num)
  rw [mem_sides_iff] at hP
  constructor <;> rintro rfl <;>
    simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hP <;>
    rcases hP with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith

/-- P が x 軸上の A，B 以外の点のとき ∠APB ≠ 60°（A，P，B は一直線上にあり，∠APB は 0° か
180°）。 -/
theorem angle_ne_of_eq_zero {P : Plane} (hA : P ≠ A) (hB : P ≠ B) (hy : P 1 = 0) :
    ∠ A P B ≠ π / 3 := by
  intro h
  have hcol : Collinear ℝ {A, P, B} := by
    rw [NyushiMath.collinear_iff_cross_eq_zero_fin_two]
    simp [A, B, hy]
  rcases collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi.1 hcol with h' | h' | h' | h'
  · exact hA h'.symm
  · exact hB h'.symm
  · rw [h'] at h
    linarith [pi_pos]
  · rw [h'] at h
    linarith [pi_pos]

/-- P ≠ A，P ≠ B，y ≧ 0 のとき，∠APB = 60° ⟺ P は円 x² + (y - 1)² = 4 の y > 0 の部分にある。 -/
theorem angle_eq_iff {P : Plane} (hA : P ≠ A) (hB : P ≠ B) (hy : 0 ≤ P 1) :
    ∠ A P B = π / 3 ↔ P 0 ^ 2 + (P 1 - 1) ^ 2 = 4 ∧ 0 < P 1 := by
  constructor
  · intro h
    have hy' : 0 < P 1 := hy.lt_of_ne fun h₀ ↦ angle_ne_of_eq_zero hA hB h₀.symm h
    exact ⟨mem_circle_of_angle hy' h, hy'⟩
  · rintro ⟨h, hy'⟩
    exact angle_of_mem_circle hy' h

/-- △CDE の辺と円 x² + (y - 1)² = 4 の y > 0 の部分の共有点は，CD 上の (0, 3)，DE 上の (-2, 1)，
EC 上の ((-1 ± √7)/2, (3 ± √7)/2) である。 -/
theorem sides_inter_circle :
    {P : Plane | P ∈ segment ℝ C D ∪ segment ℝ D E ∪ segment ℝ E C ∧
        P 0 ^ 2 + (P 1 - 1) ^ 2 = 4 ∧ 0 < P 1} =
      {!₂[0, 3], !₂[-2, 1], !₂[(-1 - √7) / 2, (3 - √7) / 2],
        !₂[(-1 + √7) / 2, (3 + √7) / 2]} := by
  have h₇ : √7 ^ 2 = 7 := sq_sqrt (by norm_num)
  have h₀ : 0 < √7 := sqrt_pos.2 (by norm_num)
  have h₃ : √7 < 3 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  ext P
  rw [Set.mem_ofPred_eq, mem_sides_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, NyushiMath.eq_vec_iff_fin_two]
  constructor
  · rintro ⟨⟨hy, -⟩ | ⟨hx, -⟩ | ⟨hy, -⟩, hK, -⟩
    · rw [hy] at hK
      exact Or.inl ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), hy⟩
    · rw [hx] at hK
      have : P 1 - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      exact Or.inr (Or.inl ⟨hx, by linarith⟩)
    -- EC：x² + (x + 1)² = 4，つまり 2x² + 2x - 3 = 0。
    · rw [hy] at hK
      have : (P 0 - (-1 - √7) / 2) * (P 0 - (-1 + √7) / 2) = 0 := by
        linear_combination hK / 2 - h₇ / 4
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
    · norm_num
    · norm_num
    · exact ⟨Or.inr (Or.inr ⟨by ring, by linarith, by linarith⟩),
        by linear_combination h₇ / 2, by linarith⟩
    · exact ⟨Or.inr (Or.inr ⟨by ring, by linarith, by linarith⟩),
        by linear_combination h₇ / 2, by linarith⟩

/-- 4点 (0, 3)，(-2, 1)，((-1 ± √7)/2, (3 ± √7)/2) は互いに異なり，x 座標が最大であるものは
((-1 + √7)/2, (3 + √7)/2) だけ（x 座標が正なのはこの点だけ）。 -/
theorem encard_and_max {s : Set Plane}
    (hs : s = {!₂[0, 3], !₂[-2, 1], !₂[(-1 - √7) / 2, (3 - √7) / 2],
      !₂[(-1 + √7) / 2, (3 + √7) / 2]}) :
    s.encard = 4 ∧ {P ∈ s | ∀ Q ∈ s, Q 0 ≤ P 0} = {!₂[(-1 + √7) / 2, (3 + √7) / 2]} := by
  have h₂ : 2 < √7 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h₃ : √7 < 3 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  subst hs
  constructor
  · rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_pair]
    · norm_num
    · rw [Ne, NyushiMath.vec_eq_iff_fin_two]
      rintro ⟨h, -⟩
      linarith
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, NyushiMath.vec_eq_iff_fin_two]
      rintro (⟨h, -⟩ | ⟨h, -⟩) <;> linarith
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, NyushiMath.vec_eq_iff_fin_two]
      rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> linarith
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp, ?_⟩, ?_⟩
    · rintro Q (rfl | rfl | rfl | rfl) <;>
        simp only [Matrix.cons_val_zero] <;> linarith
    · rintro P ⟨hP, hmax⟩
      have h := hmax !₂[(-1 + √7) / 2, (3 + √7) / 2] (by simp)
      rcases hP with rfl | rfl | rfl | rfl
      all_goals first
        | rfl
        | simp only [Matrix.cons_val_zero] at h
          linarith

/-- (2) (11) 点 P は全部で 4 個あり，(12)～(17) そのうち x 座標が最大であるものは
((-1 + √7)/2, (3 + √7)/2) だけである。 -/
theorem part2_2 :
    points.encard = 4 ∧
      {P ∈ points | ∀ Q ∈ points, Q 0 ≤ P 0} = {!₂[(-1 + √7) / 2, (3 + √7) / 2]} := by
  refine encard_and_max ?_
  rw [← sides_inter_circle]
  ext P
  exact and_congr_right fun hP ↦ angle_eq_iff (ne_of_mem_sides hP).1 (ne_of_mem_sides hP).2
    (nonneg_of_mem_sides hP)

namespace Alt.DoubleRoot

/-- 円と直線 CD：y = 3 の共有点がただ1つならば，中心は (0, 1)。円 x² + (y - t)² = 3 + t² と
y = 3 を連立した x² = 6(t - 1) の解がただ1つ（重解）だから。 -/
theorem center_one_eq_one {S : Sphere Plane} (hS : IsCircle S) : S.center 1 = 1 := by
  obtain ⟨hA, hB, hCD⟩ := hS
  rw [mem_sphere] at hA hB
  have h₀ := center_zero_eq_zero (hA.trans hB.symm)
  have hr := radius_sq_eq hA hB
  have hne : C ≠ D := NyushiMath.vec_eq_iff_fin_two.not.2 (by norm_num)
  -- (x, 3) が共有点 ⟺ x² = 6(t - 1)。
  have hmem (x : ℝ) : (!₂[x, 3] : Plane) ∈ (line[ℝ, C, D] : Set Plane) ∩ S ↔
      x ^ 2 = 6 * (S.center 1 - 1) := by
    rw [Set.mem_inter_iff, NyushiMath.coe_affineSpan_pair_eq_fin_two hne, Metric.mem_sphere,
      ← sq_eq_sq₀ dist_nonneg (hA ▸ dist_nonneg), hr, NyushiMath.dist_sq_eq_fin_two, h₀]
    simp only [C, D, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨-, h⟩
      linear_combination h
    · intro h
      exact ⟨by ring, by linear_combination h⟩
  obtain ⟨Q, hQ⟩ := Set.encard_eq_one.1 hCD
  have hQm : Q ∈ (line[ℝ, C, D] : Set Plane) ∩ S := hQ ▸ rfl
  have hQ₁ : Q 1 = 3 := by
    have := hQm.1
    rw [NyushiMath.coe_affineSpan_pair_eq_fin_two hne] at this
    simp only [C, D, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at this
    linarith
  have hQ' : Q = !₂[Q 0, 3] := NyushiMath.eq_vec_iff_fin_two.2 ⟨rfl, hQ₁⟩
  rw [hQ'] at hQm
  have hx := (hmem _).1 hQm
  -- x が解なら -x も解なので，x = -x，つまり x = 0。
  have hneg : (!₂[-Q 0, 3] : Plane) ∈ (line[ℝ, C, D] : Set Plane) ∩ S :=
    (hmem _).2 (by rw [neg_sq, hx])
  rw [hQ, Set.mem_singleton_iff, eq_comm, NyushiMath.eq_vec_iff_fin_two] at hneg
  have hQ₀ : Q 0 = 0 := by linarith [hneg.1]
  rw [hQ₀] at hx
  linarith

/-- (2) (8)～(10) 別解（重解）：2点 A，B を通り，直線 CD に接する円の方程式は x² + (y - 1)² = 4
（(8) = 0，(9) = 1，(10) = 4）。 -/
theorem part2_1 {S : Sphere Plane} (hS : IsCircle S) :
    (S : Set Plane) = {X | X 0 ^ 2 + (X 1 - 1) ^ 2 = 4} :=
  sphere_eq hS.1 hS.2.1 (center_one_eq_one hS)

end Alt.DoubleRoot

namespace Alt.Component

/-- y ≧ 0 のとき PA·PB sin∠APB = 2√3 y（ともに △APB の面積の2倍）。 -/
theorem sin_angle_mul {P : Plane} (hy : 0 ≤ P 1) :
    sin (∠ A P B) * (dist P A * dist P B) = 2 * √3 * P 1 := by
  rw [NyushiMath.sin_angle_mul_dist_mul_dist]
  simp only [A, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (-√3 - P 0) * (0 - P 1) - (√3 - P 0) * (0 - P 1) = 2 * √3 * P 1 by ring,
    abs_of_nonneg (by positivity)]

/-- P ≠ A，P ≠ B，y ≧ 0 のとき，∠APB = 60° ⟺ P は円 x² + (y - 1)² = 4 の y > 0 の部分に
ある。PA·PB cos∠APB = x² + y² - 3 と PA·PB sin∠APB = 2√3 y を，sin 60° = √3 cos 60° で結ぶ。 -/
theorem angle_eq_iff {P : Plane} (hA : P ≠ A) (hB : P ≠ B) (hy : 0 ≤ P 1) :
    ∠ A P B = π / 3 ↔ P 0 ^ 2 + (P 1 - 1) ^ 2 = 4 ∧ 0 < P 1 := by
  have h₃ : 0 < √3 := sqrt_pos.2 (by norm_num)
  have hc := cos_angle_mul P
  have hs := sin_angle_mul hy
  have hd : 0 < dist P A * dist P B := mul_pos (dist_pos.2 hA) (dist_pos.2 hB)
  constructor
  · intro h
    rw [h, cos_pi_div_three] at hc
    rw [h, sin_pi_div_three] at hs
    have hd' : dist P A * dist P B = 4 * P 1 :=
      mul_left_cancel₀ h₃.ne' (by linear_combination 2 * hs)
    exact ⟨by linear_combination hd' / 2 - hc, by linarith⟩
  · rintro ⟨h, hy'⟩
    -- cos∠APB > 0，sin∠APB = √3 cos∠APB なので tan∠APB = √3。
    have hcos : 0 < cos (∠ A P B) := pos_of_mul_pos_left (by rw [hc]; linarith) hd.le
    have hsc : sin (∠ A P B) = √3 * cos (∠ A P B) :=
      mul_right_cancel₀ hd.ne' (by linear_combination hs - √3 * hc - √3 * h)
    have hlt : ∠ A P B < π / 2 := by
      by_contra! hge
      exact hcos.not_ge (cos_nonpos_of_pi_div_two_le_of_le hge
        ((angle_le_pi _ _ _).trans (by linarith [pi_pos])))
    refine injOn_tan ⟨by linarith [pi_pos, angle_nonneg A P B], hlt⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_
    rw [tan_pi_div_three, tan_eq_sin_div_cos, hsc, mul_div_cancel_right₀ _ hcos.ne']

/-- (2) 別解（ベクトルの成分）：(11) 点 P は全部で 4 個あり，(12)～(17) そのうち x 座標が最大で
あるものは ((-1 + √7)/2, (3 + √7)/2) だけである。 -/
theorem part2_2 :
    points.encard = 4 ∧
      {P ∈ points | ∀ Q ∈ points, Q 0 ≤ P 0} = {!₂[(-1 + √7) / 2, (3 + √7) / 2]} := by
  refine encard_and_max ?_
  rw [← sides_inter_circle]
  ext P
  exact and_congr_right fun hP ↦ angle_eq_iff (ne_of_mem_sides hP).1 (ne_of_mem_sides hP).2
    (nonneg_of_mem_sides hP)

end Alt.Component

end NyushiMath.Keio.Y2026.Economics.Problem01
