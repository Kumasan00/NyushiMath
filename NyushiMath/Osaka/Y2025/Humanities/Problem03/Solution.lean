module

public import Mathlib
import NyushiMath.Lib.Integral

/-!
# 大阪大学 2025年度入試 文系 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Osaka/Y2025/Humanities/Problem03/README.md)
-/

@[expose] public section

namespace NyushiMath.Osaka.Y2025.Humanities.Problem03

open MeasureTheory Set

/-- 放物線 C の式 y = x² - 1。 -/
def f (x : ℝ) : ℝ := x ^ 2 - 1

/-- 放物線 C: y = x² - 1。 -/
def C : Set (ℝ × ℝ) := {X | X.2 = f X.1}

/-- 点 P の条件：C 上にあり，y 軸上にない。 -/
def IsP (P : ℝ × ℝ) : Prop := P ∈ C ∧ P.1 ≠ 0

/-- C の x = t における接線：点 (t, f(t)) を通り，傾きが微分係数 f'(t) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) := {X | X.2 = deriv f t * (X.1 - t) + f t}

/-- C と線分 OP および y 軸で囲まれた図形：x 座標が 0 と P の x 座標の間にあり，x 座標が同じ
線分 OP 上の点と C 上の点の間（両端を含む）にある点全体。 -/
def regionS (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X | X.1 ∈ uIcc 0 P.1 ∧ ∃ Y ∈ segment ℝ 0 P, Y.1 = X.1 ∧ X.2 ∈ uIcc (f X.1) Y.2}

/-- C と P における接線 ℓ および y 軸で囲まれた図形：x 座標が 0 と P の x 座標の間にあり，
x 座標が同じ ℓ 上の点と C 上の点の間（両端を含む）にある点全体。 -/
def regionT (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {X | X.1 ∈ uIcc 0 P.1 ∧ ∃ Y ∈ tangent P.1, Y.1 = X.1 ∧ X.2 ∈ uIcc (f X.1) Y.2}

/-- 面積 S。 -/
noncomputable def S (P : ℝ × ℝ) : ℝ := (volume (regionS P)).toReal

/-- 面積 T。 -/
noncomputable def T (P : ℝ × ℝ) : ℝ := (volume (regionT P)).toReal

/-- f'(t) = 2t。 -/
theorem deriv_f (t : ℝ) : deriv f t = 2 * t := by
  have : HasDerivAt f (2 * t) t := by
    unfold f
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  exact this.deriv

/-- 点 P の x 座標を a とすると，線分 OP 上で x 座標が x（0 と a の間）の点は直線 OP:
y = (a - 1/a)x 上の点 (x, (a - 1/a)x)。 -/
theorem exists_mem_segment_iff {a x : ℝ} (ha : a ≠ 0) (hx : x ∈ uIcc 0 a) (q : ℝ → Prop) :
    (∃ Y ∈ segment ℝ (0 : ℝ × ℝ) (a, f a), Y.1 = x ∧ q Y.2) ↔ q ((a - 1 / a) * x) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨_, ⟨θ, -, rfl⟩, h1, h2⟩
    simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul] at h1 h2
    convert h2 using 1
    subst h1
    unfold f
    field_simp
  · intro h
    refine ⟨_, ⟨x / a, ?_, rfl⟩, ?_, ?_⟩
    · rcases mem_uIcc.1 hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have ha' : 0 < a := lt_of_le_of_ne (h0.trans h1) (Ne.symm ha)
        exact ⟨div_nonneg h0 ha'.le, (div_le_one ha').2 h1⟩
      · have ha' : a < 0 := lt_of_le_of_ne (h0.trans h1) ha
        exact ⟨div_nonneg_of_nonpos h1 ha'.le, (div_le_one_of_neg ha').2 h0⟩
    · simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul]
      field_simp
    · simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul]
      convert h using 1
      unfold f
      field_simp

/-- 0 と a の間の x で，放物線 C は直線 OP より下（直線上を含む）にある。 -/
theorem f_le_line {a x : ℝ} (ha : a ≠ 0) (hx : x ∈ uIcc 0 a) : f x ≤ (a - 1 / a) * x := by
  have key : (a - 1 / a) * x - f x = (a - x) * (x + 1 / a) := by
    unfold f
    field_simp
    ring
  rw [← sub_nonneg, key]
  rcases mem_uIcc.1 hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have ha' : 0 < a := lt_of_le_of_ne (h0.trans h1) (Ne.symm ha)
    exact mul_nonneg (by linarith) (by positivity)
  · have ha' : a < 0 := lt_of_le_of_ne (h0.trans h1) ha
    have : 1 / a < 0 := one_div_neg.2 ha'
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- S の図形は，0 と a の間の x で C と直線 OP: y = (a - 1/a)x の間にある部分。 -/
theorem regionS_eq {a : ℝ} (ha : a ≠ 0) :
    regionS (a, f a) = {X | X.1 ∈ uIcc 0 a ∧ X.2 ∈ Icc (f X.1) ((a - 1 / a) * X.1)} := by
  ext ⟨x, y⟩
  simp only [regionS, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h⟩
    have := (exists_mem_segment_iff ha hx (fun z ↦ y ∈ uIcc (f x) z)).1 h
    beta_reduce at this
    exact ⟨hx, by rwa [uIcc_of_le (f_le_line ha hx)] at this⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, (exists_mem_segment_iff ha hx (fun z ↦ y ∈ uIcc (f x) z)).2 ?_⟩
    rwa [uIcc_of_le (f_le_line ha hx)]

/-- S = |a|³/6 + |a|/2。 -/
theorem S_eq {a : ℝ} (ha : a ≠ 0) : S (a, f a) = |a| ^ 3 / 6 + |a| / 2 := by
  have hg : Continuous fun x : ℝ ↦ (a - 1 / a) * x := by fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  rw [S, regionS_eq ha, uIcc, NyushiMath.area_between hf.measurable hg.measurable inf_le_sup
    hf.integrableOn_Icc hg.integrableOn_Icc (fun x hx ↦ f_le_line ha hx)]
  have hF (x : ℝ) : HasDerivAt (fun x ↦ (a - 1 / a) * x ^ 2 / 2 - x ^ 3 / 3 + x)
      ((a - 1 / a) * x - f x) x := by
    have := ((((hasDerivAt_pow 2 x).const_mul (a - 1 / a)).div_const 2).sub
      ((hasDerivAt_pow 3 x).div_const 3)).add (hasDerivAt_id x)
    convert this using 1
    · rfl
    · unfold f
      simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    ((hg.sub hf).intervalIntegrable _ _)]
  rcases lt_or_gt_of_ne ha with h | h
  · simp [h.le, abs_of_neg h]
    field_simp
    ring
  · simp [h.le, abs_of_pos h]
    field_simp
    ring

/-- 接線 ℓ は C より下（C 上を含む）にある：f(x) - (2a(x - a) + f(a)) = (x - a)² ≥ 0。 -/
theorem tangent_le_f (a x : ℝ) : 2 * a * (x - a) + f a ≤ f x := by
  have : f x - (2 * a * (x - a) + f a) = (x - a) ^ 2 := by unfold f; ring
  nlinarith [sq_nonneg (x - a)]

/-- T の図形は，0 と a の間の x で接線 ℓ: y = 2a(x - a) + f(a) と C の間にある部分。 -/
theorem regionT_eq (a : ℝ) :
    regionT (a, f a) = {X | X.1 ∈ uIcc 0 a ∧ X.2 ∈ Icc (2 * a * (X.1 - a) + f a) (f X.1)} := by
  ext ⟨x, y⟩
  simp only [regionT, tangent, deriv_f, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, Y, hY, rfl, h⟩
    rw [hY, uIcc_of_ge (tangent_le_f a _)] at h
    exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩
    refine ⟨hx, (x, 2 * a * (x - a) + f a), rfl, rfl, ?_⟩
    rwa [uIcc_of_ge (tangent_le_f a _)]

/-- T = |a|³/3。 -/
theorem T_eq {a : ℝ} (ha : a ≠ 0) : T (a, f a) = |a| ^ 3 / 3 := by
  have hg : Continuous fun x : ℝ ↦ 2 * a * (x - a) + f a := by fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  rw [T, regionT_eq, uIcc, NyushiMath.area_between hg.measurable hf.measurable inf_le_sup
    hg.integrableOn_Icc hf.integrableOn_Icc (fun x _ ↦ tangent_le_f a x)]
  have : (fun x ↦ f x - (2 * a * (x - a) + f a)) = fun x ↦ (x - a) ^ 2 := by
    funext x
    unfold f
    ring
  rw [this]
  rcases lt_or_gt_of_ne ha with h | h
  · simp only [inf_of_le_right h.le, sup_of_le_left h.le, NyushiMath.integral_sub_left_sq,
      abs_of_neg h]
    ring
  · simp only [inf_of_le_left h.le, sup_of_le_right h.le, NyushiMath.integral_sub_right_sq,
      abs_of_pos h]
    ring

/-- q ≥ 0 のとき q/2 - q³/6 ≤ 1/3：1/3 - (q/2 - q³/6) = (q - 1)²(q + 2)/6 ≥ 0。 -/
theorem le_one_third {q : ℝ} (hq : 0 ≤ q) : q ^ 3 / 6 + q / 2 - q ^ 3 / 3 ≤ 1 / 3 := by
  nlinarith [mul_nonneg (sq_nonneg (q - 1)) (by linarith : 0 ≤ q + 2)]

/-- S - T の最大値は 1/3。 -/
theorem main : IsGreatest ((fun P ↦ S P - T P) '' {P | IsP P}) (1 / 3) := by
  refine ⟨⟨(1, f 1), ⟨rfl, one_ne_zero⟩, ?_⟩, ?_⟩
  · simp only [S_eq one_ne_zero, T_eq one_ne_zero]
    norm_num
  · rintro _ ⟨⟨a, b⟩, ⟨hC, ha⟩, rfl⟩
    simp only [C, mem_ofPred_eq] at hC ha
    subst hC
    simp only [S_eq ha, T_eq ha]
    exact le_one_third (abs_nonneg a)

end NyushiMath.Osaka.Y2025.Humanities.Problem03
