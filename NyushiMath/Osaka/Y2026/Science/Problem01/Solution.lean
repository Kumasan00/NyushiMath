module

public import Mathlib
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
theorem sqrt_five_bounds : 2 < √5 ∧ √5 < 3 := by
  constructor
  · rw [show (2 : ℝ) = √(2 ^ 2) by simp]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 : ℝ) = √(3 ^ 2) by simp]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- 0 < (√5 - 1)/2 < 1。 -/
theorem mem_Ioo_alpha : (√5 - 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := sqrt_five_bounds
  constructor <;> linarith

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

/-- (2) の対象：0 < t < 1 の範囲で S(t) を最大にする t。 -/
def IsMaximizer (t : ℝ) : Prop := t ∈ Set.Ioo 0 1 ∧ IsGreatest (S '' Set.Ioo 0 1) (S t)

/-- (2) 0 < t < 1 における S(t) の最大値は (5√5 - 11)/3 で，最大にする t の値は (√5 - 1)/2。 -/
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

end NyushiMath.Osaka.Y2026.Science.Problem01
