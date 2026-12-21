module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Coordinate
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.Triangle

/-!
# 大阪大学 2026年度入試 理系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2026/Science/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2026.Science.Problem01

open MeasureTheory Real

/-- 曲線 C: y = x - x³。 -/
def curve (x : ℝ) : ℝ := x - x ^ 3

/-- C 上の点 (s, s - s³) における C の接線 ℓ_s：その点を通り，傾きが微分係数の直線。 -/
noncomputable def tangent (s : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv curve s * (X.1 - s) + curve s}

/-- ℓ₀ と ℓ₁ の交点 P（交点全体の集合）。 -/
noncomputable def P : Set (ℝ × ℝ) := tangent 0 ∩ tangent 1

/-- ℓ₀ と ℓ_t の交点 Q（交点全体の集合）。 -/
noncomputable def Q (t : ℝ) : Set (ℝ × ℝ) := tangent 0 ∩ tangent t

/-- ℓ₁ と ℓ_t の交点 R（交点全体の集合）。 -/
noncomputable def R (t : ℝ) : Set (ℝ × ℝ) := tangent 1 ∩ tangent t

/-- 三角形 PQR（P, Q, R の凸包）の面積 S(t)。 -/
noncomputable def S (t : ℝ) : ℝ := (volume (convexHull ℝ (P ∪ Q t ∪ R t))).toReal

/-- C の x = s における微分係数は 1 - 3s²。 -/
theorem hasDerivAt_curve (s : ℝ) : HasDerivAt curve (1 - 3 * s ^ 2) s := by
  have h := (hasDerivAt_id s).sub (hasDerivAt_pow 3 s)
  norm_num at h
  exact h

/-- 接線 ℓ_s は y = (1 - 3s²)x + 2s³。 -/
theorem tangent_eq (s : ℝ) : tangent s = {X | X.2 = (1 - 3 * s ^ 2) * X.1 + 2 * s ^ 3} := by
  ext X
  simp only [tangent, (hasDerivAt_curve s).deriv, curve, Set.mem_ofPred_eq]
  constructor <;> intro h <;> rw [h] <;> ring

/-- a ≠ b，a + b ≠ 0 のとき，ℓ_a と ℓ_b はただ1点で交わり，交点の x 座標は
2(a² + ab + b²)/(3(a + b))。 -/
theorem tangent_inter {a b : ℝ} (hab : a ≠ b) (hab' : a + b ≠ 0) :
    tangent a ∩ tangent b =
      {(2 * (a ^ 2 + a * b + b ^ 2) / (3 * (a + b)),
        (1 - 3 * a ^ 2) * (2 * (a ^ 2 + a * b + b ^ 2) / (3 * (a + b))) + 2 * a ^ 3)} := by
  have hsub : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  ext ⟨x, y⟩
  simp only [tangent_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    -- y を消去すると 3(b - a)(b + a)x = 2(b - a)(a² + ab + b²)
    have hx : x = 2 * (a ^ 2 + a * b + b ^ 2) / (3 * (a + b)) := by
      rw [eq_div_iff (by positivity)]
      apply mul_left_cancel₀ hsub
      linear_combination h₂ - h₁
    exact ⟨hx, by rw [← hx, h₁]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    field_simp
    ring

/-- P = (2/3, 2/3)。 -/
theorem P_eq : P = {(2 / 3, 2 / 3)} := by
  rw [P, tangent_inter (by norm_num) (by norm_num)]
  norm_num

/-- t ≠ 0 のとき，Q = (2t/3, 2t/3)。 -/
theorem Q_eq {t : ℝ} (ht : t ≠ 0) : Q t = {(2 * t / 3, 2 * t / 3)} := by
  rw [Q, tangent_inter (Ne.symm ht) (by simpa using ht)]
  norm_num
  field_simp

/-- 0 < t < 1 のとき，R = (2(1 + t + t²)/(3(1 + t)), 2(1 - t)(1 + 2t)/(3(1 + t)))。 -/
theorem R_eq {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    R t = {(2 * (1 + t + t ^ 2) / (3 * (1 + t)), 2 * (1 - t) * (1 + 2 * t) / (3 * (1 + t)))} := by
  rw [R, tangent_inter ht₁.ne' (by positivity)]
  congr 2
  · ring
  · field_simp
    ring

/-- (1) 0 < t < 1 のとき，S(t) = 2t²(1 - t)/(3(1 + t))。 -/
theorem part1 (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    S t = 2 * t ^ 2 * (1 - t) / (3 * (1 + t)) := by
  -- 三角形の面積公式で R を基準に計算すると，½ · 4t²(1 - t)/(3(1 + t))
  rw [S, P_eq, Q_eq ht₀.ne', R_eq ht₀ ht₁, Set.union_singleton, Set.singleton_union,
    NyushiMath.area_triangle]
  have key : ∀ x : ℝ, x = 2 * (2 * t ^ 2 * (1 - t) / (3 * (1 + t))) →
      |x| / 2 = 2 * t ^ 2 * (1 - t) / (3 * (1 + t)) := by
    rintro x rfl
    have := sub_pos.2 ht₁
    rw [abs_of_pos (by positivity)]
    ring
  apply key
  field_simp
  ring

/-- 2 < √5 < 3。 -/
theorem sqrt_five_bounds : 2 < √5 ∧ √5 < 3 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- 0 < (√5 - 1)/2 < 1。 -/
theorem mem_Ioo_alpha : (√5 - 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := sqrt_five_bounds
  constructor <;> linarith

/-- S(t) の式 2t²(1 - t)/(3(1 + t)) の導関数は，商の微分法より -4t(t² + t - 1)/(3(1 + t)²)
（1 + t ≠ 0 のとき）。 -/
theorem hasDerivAt_area {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 * (1 - t) / (3 * (1 + t)))
      (-4 * t * (t ^ 2 + t - 1) / (3 * (1 + t) ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have hden : HasDerivAt (fun t : ℝ ↦ 3 * (1 + t)) 3 t := by
    simpa using ((hasDerivAt_id t).const_add 1).const_mul (3 : ℝ)
  convert (h1.mul h2).div hden (mul_ne_zero three_ne_zero ht) using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- t² + t - 1 = (t - (√5 - 1)/2)(t + (√5 + 1)/2)：t² + t - 1 = 0 の解は t = (-1 ± √5)/2。 -/
theorem sq_add_sub_one_eq (t : ℝ) :
    t ^ 2 + t - 1 = (t - (√5 - 1) / 2) * (t + (√5 + 1) / 2) := by
  have h : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  linear_combination h / 4

/-- 0 ≤ t ≤ (√5 - 1)/2 で S(t) の式は増加する：0 < t < (√5 - 1)/2 では t² + t - 1 < 0 なので
導関数は正。 -/
theorem strictMonoOn_area :
    StrictMonoOn (fun t : ℝ ↦ 2 * t ^ 2 * (1 - t) / (3 * (1 + t))) (Set.Icc 0 ((√5 - 1) / 2)) := by
  have h₅ := sqrt_five_bounds
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (f' := fun x ↦ -4 * x * (x ^ 2 + x - 1) / (3 * (1 + x) ^ 2))
    (fun x hx ↦ (hasDerivAt_area (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne').continuousAt
      |>.continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;> rw [interior_Icc] at hx
  · exact (hasDerivAt_area (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne').hasDerivWithinAt
  · obtain ⟨hx₀, hx₁⟩ := hx
    have hneg : x ^ 2 + x - 1 < 0 := by
      rw [sq_add_sub_one_eq]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have : 0 < -4 * x * (x ^ 2 + x - 1) := by nlinarith
    exact div_pos this (by positivity)

/-- (√5 - 1)/2 ≤ t ≤ 1 で S(t) の式は減少する：(√5 - 1)/2 < t < 1 では t² + t - 1 > 0 なので
導関数は負。 -/
theorem strictAntiOn_area :
    StrictAntiOn (fun t : ℝ ↦ 2 * t ^ 2 * (1 - t) / (3 * (1 + t))) (Set.Icc ((√5 - 1) / 2) 1) := by
  have h₅ := sqrt_five_bounds
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (f' := fun x ↦ -4 * x * (x ^ 2 + x - 1) / (3 * (1 + x) ^ 2))
    (fun x hx ↦ (hasDerivAt_area (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne').continuousAt
      |>.continuousWithinAt) (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;> rw [interior_Icc] at hx
  · exact (hasDerivAt_area (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne').hasDerivWithinAt
  · obtain ⟨hx₀, hx₁⟩ := hx
    have hpos : 0 < x ^ 2 + x - 1 := by
      rw [sq_add_sub_one_eq]
      exact mul_pos (by linarith) (by linarith)
    have : -4 * x * (x ^ 2 + x - 1) < 0 := by nlinarith
    exact div_neg_of_neg_of_pos this (by nlinarith)

/-- α = (√5 - 1)/2 は α² + α - 1 = 0 の解なので，α² = 1 - α。 -/
theorem alpha_sq : ((√5 - 1) / 2) ^ 2 = 1 - (√5 - 1) / 2 := by
  have h : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  linear_combination h / 4

/-- α = (√5 - 1)/2 のとき，α² = 1 - α で次数を下げると 2α²(1 - α)/(3(1 + α)) = (5√5 - 11)/3。 -/
theorem area_alpha :
    2 * ((√5 - 1) / 2) ^ 2 * (1 - (√5 - 1) / 2) / (3 * (1 + (√5 - 1) / 2)) =
      (5 * √5 - 11) / 3 := by
  have h₅ := sqrt_five_bounds
  rw [div_eq_div_iff (by linarith) (by norm_num)]
  linear_combination (-6 * ((√5 - 1) / 2) - 18) * alpha_sq

/-- S((√5 - 1)/2) = (5√5 - 11)/3。 -/
theorem S_alpha : S ((√5 - 1) / 2) = (5 * √5 - 11) / 3 := by
  rw [part1 _ mem_Ioo_alpha.1 mem_Ioo_alpha.2, area_alpha]

/-- 増減表より，0 < t < 1，t ≠ (√5 - 1)/2 なら S(t) < S((√5 - 1)/2)。 -/
theorem S_lt_S_alpha {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (hne : t ≠ (√5 - 1) / 2) :
    S t < S ((√5 - 1) / 2) := by
  have hα := mem_Ioo_alpha
  rw [part1 t ht₀ ht₁, part1 _ hα.1 hα.2]
  exact NyushiMath.lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc strictMonoOn_area strictAntiOn_area
    ⟨hα.1.le, hα.2.le⟩ ⟨ht₀.le, ht₁.le⟩ hne

/-- (2) の対象：0 < t < 1 の範囲で S(t) を最大にする t。 -/
def IsMaximizer (t : ℝ) : Prop := t ∈ Set.Ioo 0 1 ∧ IsGreatest (S '' Set.Ioo 0 1) (S t)

/-- (2) 0 < t < 1 における S(t) の最大値は (5√5 - 11)/3 で，最大にする t の値は (√5 - 1)/2。 -/
theorem part2 :
    IsGreatest (S '' Set.Ioo 0 1) ((5 * √5 - 11) / 3) ∧
      ∀ t, IsMaximizer t ↔ t = (√5 - 1) / 2 := by
  have hα := mem_Ioo_alpha
  have hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, S t ≤ S ((√5 - 1) / 2) := fun t ht ↦ by
    by_cases h : t = (√5 - 1) / 2
    · rw [h]
    · exact (S_lt_S_alpha ht.1 ht.2 h).le
  have hgreat : IsGreatest (S '' Set.Ioo 0 1) ((5 * √5 - 11) / 3) := by
    rw [← S_alpha]
    exact ⟨⟨_, hα, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩
  refine ⟨hgreat, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨ht, hmax⟩
    by_contra hne
    exact (hmax.2 ⟨_, hα, rfl⟩).not_gt (S_lt_S_alpha ht.1 ht.2 hne)
  · rintro rfl
    exact ⟨hα, S_alpha ▸ hgreat⟩

namespace Alt.InnerProduct

open RealInnerProductSpace

/-- PQ→ = (2(t - 1)/3)(1, 1)：P(2/3, 2/3) と Q(2t/3, 2t/3) はともに ℓ₀: y = x 上にある。 -/
theorem vec_PQ (t : ℝ) :
    (!₂[2 * t / 3, 2 * t / 3] : EuclideanSpace ℝ (Fin 2)) - !₂[2 / 3, 2 / 3] =
      (2 * (t - 1) / 3) • !₂[1, 1] := by
  ext i
  fin_cases i <;> simp <;> ring

/-- 0 < t < 1 のとき，PR→ = (2t²/(3(1 + t)))(1, -2)：P と R はともに ℓ₁: y = -2x + 2 上にある。 -/
theorem vec_PR {t : ℝ} (ht₀ : 0 < t) :
    (!₂[2 * (1 + t + t ^ 2) / (3 * (1 + t)), 2 * (1 - t) * (1 + 2 * t) / (3 * (1 + t))] :
        EuclideanSpace ℝ (Fin 2)) - !₂[2 / 3, 2 / 3] =
      (2 * t ^ 2 / (3 * (1 + t))) • !₂[1, -2] := by
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- PQ→ = a(1, 1)，PR→ = b(1, -2) のとき，
|PQ→|²|PR→|² - (PQ→·PR→)² = (ab)²(2 · 5 - (-1)²) = (3ab)²。 -/
theorem radicand_eq (a b : ℝ) :
    ‖a • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
        ‖b • (!₂[1, -2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 -
      ⟪a • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)), b • !₂[1, -2]⟫ ^ 2 = (3 * (a * b)) ^ 2 := by
  simp [NyushiMath.norm_sq_eq_fin_two, norm_smul, mul_pow, inner_smul_left, inner_smul_right,
    NyushiMath.inner_eq_fin_two]
  ring

/-- (1) 別解（内積）：0 < t < 1 のとき，S(t) = ½√(|PQ→|²|PR→|² - (PQ→·PR→)²)
= 2t²(1 - t)/(3(1 + t))。 -/
theorem part1 (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
    S t = 2 * t ^ 2 * (1 - t) / (3 * (1 + t)) := by
  rw [S, P_eq, Q_eq ht₀.ne', R_eq ht₀ ht₁, Set.union_singleton, Set.singleton_union,
    NyushiMath.volume_convexHull_toLp_fin_two, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton, Set.insert_comm, Set.pair_comm, NyushiMath.area_triangle_inner]
  simp only
  rw [vec_PQ, vec_PR ht₀, radicand_eq, Real.sqrt_sq_eq_abs]
  have h1 : 0 < 1 - t := sub_pos.2 ht₁
  rw [abs_of_neg (by
    have : 2 * (t - 1) / 3 * (2 * t ^ 2 / (3 * (1 + t))) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith)]
  field_simp
  ring

end Alt.InnerProduct

namespace Alt.Factorization

/-- 最大値との差の分子の因数分解：(5√5 - 11)(1 + t) - 2t²(1 - t) = 2(t - (√5 - 1)/2)²(t + √5 - 2)。
t = (√5 - 1)/2（t² + t - 1 = 0 の正の解）は重解。 -/
theorem factor_eq (t : ℝ) :
    (5 * √5 - 11) * (1 + t) - 2 * t ^ 2 * (1 - t) = 2 * (t - (√5 - 1) / 2) ^ 2 * (t + √5 - 2) := by
  have h : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  linear_combination (3 * t - √5 + 4) / 2 * h

/-- 0 < t < 1 のとき，S(t) ≤ (5√5 - 11)/3 で，等号は t = (√5 - 1)/2 のときに限る。 -/
theorem S_le {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    S t ≤ (5 * √5 - 11) / 3 ∧ (S t = (5 * √5 - 11) / 3 ↔ t = (√5 - 1) / 2) := by
  have h₅ := sqrt_five_bounds.1
  have hd : 0 < 3 * (1 + t) := by positivity
  have hpos : 0 < t + √5 - 2 := by linarith
  have hf := factor_eq t
  rw [part1 t ht₀ ht₁]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hd (by norm_num)]
    nlinarith [mul_nonneg (sq_nonneg (t - (√5 - 1) / 2)) hpos.le]
  · rw [div_eq_div_iff hd.ne' (by norm_num)]
    constructor
    · intro h
      have h0 : (t - (√5 - 1) / 2) ^ 2 * (t + √5 - 2) = 0 := by linarith
      have := (mul_eq_zero.1 h0).resolve_right hpos.ne'
      linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]
    · rintro rfl
      rw [sub_self] at hf
      linear_combination -3 * hf

/-- (2) 別解（因数分解）：0 < t < 1 における S(t) の最大値は (5√5 - 11)/3 で，最大にする t の値は
(√5 - 1)/2。 -/
theorem part2 :
    IsGreatest (S '' Set.Ioo 0 1) ((5 * √5 - 11) / 3) ∧
      ∀ t, IsMaximizer t ↔ t = (√5 - 1) / 2 := by
  have hα := mem_Ioo_alpha
  have hSα := (S_le hα.1 hα.2).2.2 rfl
  have hupper : (5 * √5 - 11) / 3 ∈ upperBounds (S '' Set.Ioo 0 1) := by
    rintro _ ⟨t, ht, rfl⟩
    exact (S_le ht.1 ht.2).1
  have hgreat : IsGreatest (S '' Set.Ioo 0 1) ((5 * √5 - 11) / 3) :=
    ⟨⟨_, hα, hSα⟩, hupper⟩
  refine ⟨hgreat, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨ht, hmax⟩
    apply ((S_le ht.1 ht.2).2).1
    exact le_antisymm (hupper hmax.1) (hSα ▸ hmax.2 ⟨_, hα, rfl⟩)
  · rintro rfl
    exact ⟨hα, hSα ▸ hgreat⟩

end Alt.Factorization

end NyushiMath.Osaka.Y2026.Science.Problem01
