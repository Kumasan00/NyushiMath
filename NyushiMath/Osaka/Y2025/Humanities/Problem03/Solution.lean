module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Integral
import NyushiMath.Lib.RegionBetween
import NyushiMath.Lib.Triangle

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

/-- y 軸。 -/
def yAxis : Set (ℝ × ℝ) := {X | X.1 = 0}

/-- C と線分 OP および y 軸で囲まれた図形：C，線分 OP，y 軸のどれの上にもない点のうち，
これらを横切らずに行ける範囲（C，線分 OP，y 軸の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def regionS (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure {X | X ∉ C ∪ segment ℝ 0 P ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ segment ℝ 0 P ∪ yAxis)ᶜ X)}

/-- C と P における接線 ℓ および y 軸で囲まれた図形：C，ℓ，y 軸のどれの上にもない点のうち，
これらを横切らずに行ける範囲（C，ℓ，y 軸の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた部分は境界を含む）。 -/
def regionT (P : ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure {X | X ∉ C ∪ tangent P.1 ∪ yAxis ∧
    Bornology.IsBounded (connectedComponentIn (C ∪ tangent P.1 ∪ yAxis)ᶜ X)}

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

/-- 0 と a の間（両端を除く）の x で，放物線 C は直線 OP より真に下にある：
(a - 1/a)x - f(x) = (a - x)(x + 1/a) > 0。 -/
theorem f_lt_line {a x : ℝ} (ha : a ≠ 0) (hx : x ∈ uIoo 0 a) : f x < (a - 1 / a) * x := by
  have key : (a - 1 / a) * x - f x = (a - x) * (x + 1 / a) := by
    unfold f
    field_simp
    ring
  rw [← sub_pos, key]
  rcases lt_or_gt_of_ne ha with ha' | ha'
  · rw [uIoo_of_gt ha'] at hx
    have : 1 / a < 0 := one_div_neg.2 ha'
    exact mul_pos_of_neg_of_neg (by linarith [hx.1]) (by linarith [hx.2])
  · rw [uIoo_of_lt ha'] at hx
    have : 0 < 1 / a := one_div_pos.2 ha'
    exact mul_pos (by linarith [hx.2]) (by linarith [hx.1])

/-- 直線 OP: y = (a - 1/a)x は x = a で P を通る：(a - 1/a)a = f(a)。 -/
theorem line_at_a {a : ℝ} (ha : a ≠ 0) : (a - 1 / a) * a = f a := by
  unfold f
  field_simp

/-- 点 Y が線分 OP 上にあるのは，Y の x 座標が 0 と a の間にあり，Y が直線 OP: y = (a - 1/a)x
上にあるとき。 -/
theorem mem_segment_iff {a : ℝ} (ha : a ≠ 0) (Y : ℝ × ℝ) :
    Y ∈ segment ℝ (0 : ℝ × ℝ) (a, f a) ↔ Y.1 ∈ uIcc 0 a ∧ Y.2 = (a - 1 / a) * Y.1 := by
  constructor
  · intro hY
    have h1 : Y.1 ∈ uIcc 0 a := by
      rw [segment_eq_image] at hY
      obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hY
      simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul]
      rcases le_total 0 a with h | h
      · rw [uIcc_of_le h]
        exact ⟨by positivity, by nlinarith⟩
      · rw [uIcc_of_ge h]
        exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨h1, ((exists_mem_segment_iff ha h1 (· = Y.2)).1 ⟨Y, hY, rfl, rfl⟩).symm⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨Z, hZ, hZ1, hZ2⟩ := (exists_mem_segment_iff ha h1 (· = Y.2)).2 h2.symm
    rwa [← Prod.ext hZ1 hZ2]

/-- 0 と a の間（両端を含む）の x が 0 とも a とも異なれば，x は 0 と a の間（両端を除く）にある。 -/
theorem mem_uIoo_of_mem_uIcc {a x : ℝ} (hx : x ∈ uIcc 0 a) (h0 : x ≠ 0) (ha : x ≠ a) :
    x ∈ uIoo 0 a := by
  rcases le_total 0 a with h | h
  · rw [uIcc_of_le h] at hx
    rw [uIoo_of_le h]
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 ha⟩
  · rw [uIcc_of_ge h] at hx
    rw [uIoo_of_ge h]
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm ha), lt_of_le_of_ne hx.2 h0⟩

/-- S の図形は，0 と a の間の x で C と直線 OP: y = (a - 1/a)x の間にある部分（境界を含む）。 -/
theorem regionS_eq {a : ℝ} (ha : a ≠ 0) :
    regionS (a, f a) = {X | X.1 ∈ uIcc 0 a ∧ X.2 ∈ Icc (f X.1) ((a - 1 / a) * X.1)} := by
  have hf : Continuous f := by unfold f; fun_prop
  have hS : ∀ q : ℝ × ℝ, q ∉ C ∪ segment ℝ 0 (a, f a) ∪ yAxis ↔
      q.2 ≠ f q.1 ∧ ¬ (q.1 ∈ uIcc 0 a ∧ q.2 = (a - 1 / a) * q.1) ∧ q.1 ≠ 0 := by
    intro q
    simp only [C, yAxis, mem_union, mem_ofPred_eq, mem_segment_iff ha, not_or, and_assoc, ne_eq]
  have hRS : regionBetween f (fun x ↦ (a - 1 / a) * x) (Ioo (0 ⊓ a) (0 ⊔ a)) ⊆
      (C ∪ segment ℝ 0 (a, f a) ∪ yAxis)ᶜ := by
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩
    rw [mem_compl_iff, hS]
    exact ⟨h₁.ne', fun h ↦ h₂.ne h.2, ne_of_mem_of_not_mem hx left_notMem_uIoo⟩
  refine NyushiMath.closure_enclosed_eq_between hf (by fun_prop) (inf_lt_sup.2 ha.symm)
    (fun x hx ↦ f_lt_line ha hx) hRS ?_ ?_
  · rintro ⟨x, y⟩ hx ⟨h₁, h₂⟩ hq
    rw [mem_compl_iff, hS] at hq
    obtain ⟨hc, hl, h0⟩ := hq
    dsimp only at hx h₁ h₂ hc hl h0
    have hl' : y ≠ (a - 1 / a) * x := fun h ↦ hl ⟨hx, h⟩
    have hxa : x ≠ a := by
      rintro rfl
      exact hc (le_antisymm (by linarith [line_at_a ha]) h₁)
    exact ⟨mem_uIoo_of_mem_uIcc hx h0 hxa, lt_of_le_of_ne h₁ (Ne.symm hc),
      lt_of_le_of_ne h₂ hl'⟩
  rintro ⟨x, y⟩ hp hR
  rw [hS] at hp
  obtain ⟨hc, hl, h0⟩ := hp
  dsimp only at hc hl h0
  rcases lt_or_gt_of_ne hc with hc | hc
  · -- C より下（線分 OP より下）：下向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
      (fun t ht ↦ ?_)
    rw [hS]
    simp only [mul_zero, add_zero, mul_neg, mul_one]
    exact ⟨(by linarith : y + -t < f x).ne, fun h ↦ by linarith [f_le_line ha h.1, h.2], h0⟩
  by_cases hx : x ∈ uIcc 0 a ∧ y ≤ (a - 1 / a) * x
  · -- C より上で線分 OP 以下：S の図形の点か線分 OP 上の点になり，仮定に反する
    exfalso
    rcases hx.2.lt_or_eq with h | h
    · refine hR ⟨mem_uIoo_of_mem_uIcc hx.1 h0 ?_, hc, h⟩
      rintro rfl
      linarith [line_at_a ha]
    · exact hl ⟨hx.1, h⟩
  · -- C より上で，線分 OP の上か線分 OP のない範囲：上向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
      (fun t ht ↦ ?_)
    rw [hS]
    simp only [mul_zero, add_zero, mul_one]
    exact ⟨(by linarith : f x < y + t).ne', fun h ↦ hx ⟨h.1, by linarith [h.2]⟩, h0⟩

/-- S = |a|³/6 + |a|/2。 -/
theorem S_eq {a : ℝ} (ha : a ≠ 0) : S (a, f a) = |a| ^ 3 / 6 + |a| / 2 := by
  have hg : Continuous fun x : ℝ ↦ (a - 1 / a) * x := by fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  rw [S, regionS_eq ha, uIcc, NyushiMath.area_between hf.measurable hg.measurable inf_le_sup
    hf.integrableOn_Icc hg.integrableOn_Icc (fun x hx ↦ f_le_line ha hx)]
  simp only [f]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, integral_pow, integral_id]
  · rcases lt_or_gt_of_ne ha with h | h
    · simp [h.le, abs_of_neg h]
      field_simp
      ring
    · simp [h.le, abs_of_pos h]
      field_simp
      ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- 接線 ℓ は C より下（C 上を含む）にある：f(x) - (2a(x - a) + f(a)) = (x - a)² ≥ 0。 -/
theorem tangent_le_f (a x : ℝ) : 2 * a * (x - a) + f a ≤ f x := by
  have : f x - (2 * a * (x - a) + f a) = (x - a) ^ 2 := by unfold f; ring
  nlinarith [sq_nonneg (x - a)]

/-- 接線 ℓ の式：ℓ は y = 2a(x - a) + f(a)。 -/
theorem tangent_eq (a : ℝ) : tangent a = {X | X.2 = 2 * a * (X.1 - a) + f a} := by
  simp only [tangent, deriv_f]

/-- x ≠ a のとき，接線 ℓ は C より真に下にある：f(x) - (2a(x - a) + f(a)) = (x - a)² > 0。 -/
theorem tangent_lt_f {a x : ℝ} (hx : x ≠ a) : 2 * a * (x - a) + f a < f x := by
  have h : f x - (2 * a * (x - a) + f a) = (x - a) ^ 2 := by unfold f; ring
  have : 0 < (x - a) ^ 2 := by
    have := sub_ne_zero.2 hx
    positivity
  linarith

/-- T の図形は，0 と a の間の x で接線 ℓ: y = 2a(x - a) + f(a) と C の間にある部分（境界を含む）。 -/
theorem regionT_eq {a : ℝ} (ha : a ≠ 0) :
    regionT (a, f a) =
      {X | X.1 ∈ uIcc 0 a ∧ X.2 ∈ Icc (2 * a * (X.1 - a) + f a) (f X.1)} := by
  have hf : Continuous f := by unfold f; fun_prop
  have e (X : ℝ) : f X = 2 * a * (X - a) + f a + (X - a) ^ 2 := by unfold f; ring
  have hS : ∀ q : ℝ × ℝ, q ∉ C ∪ tangent a ∪ yAxis ↔
      q.2 ≠ f q.1 ∧ q.2 ≠ 2 * a * (q.1 - a) + f a ∧ q.1 ≠ 0 := by
    intro q
    simp only [C, tangent_eq, yAxis, mem_union, mem_ofPred_eq, not_or, and_assoc, ne_eq]
  have hRS : regionBetween (fun x ↦ 2 * a * (x - a) + f a) f (Ioo (0 ⊓ a) (0 ⊔ a)) ⊆
      (C ∪ tangent a ∪ yAxis)ᶜ := by
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩
    rw [mem_compl_iff, hS]
    exact ⟨h₂.ne, h₁.ne', ne_of_mem_of_not_mem hx left_notMem_uIoo⟩
  refine NyushiMath.closure_enclosed_eq_between (by fun_prop) hf (inf_lt_sup.2 ha.symm)
    (fun x hx ↦ tangent_lt_f (ne_of_mem_of_not_mem hx right_notMem_uIoo)) hRS ?_ ?_
  · rintro ⟨x, y⟩ hx ⟨h₁, h₂⟩ hq
    rw [mem_compl_iff, hS] at hq
    obtain ⟨hc, hl, h0⟩ := hq
    dsimp only at hx h₁ h₂ hc hl h0
    have hxa : x ≠ a := by
      rintro rfl
      exact hc (le_antisymm h₂ (by linarith))
    exact ⟨mem_uIoo_of_mem_uIcc hx h0 hxa, lt_of_le_of_ne h₁ (Ne.symm hl),
      lt_of_le_of_ne h₂ hc⟩
  rintro ⟨x, y⟩ hp hR
  rw [hS] at hp
  obtain ⟨hc, hl, h0⟩ := hp
  dsimp only at hc hl h0
  rcases lt_or_gt_of_ne hl with hl | hl
  · -- ℓ より下（C より下）：下向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, -1)) (by simp)
      (fun t ht ↦ ?_)
    rw [hS]
    simp only [mul_zero, add_zero, mul_neg, mul_one]
    exact ⟨fun h ↦ by linarith [tangent_le_f a x], fun h ↦ by linarith, h0⟩
  rcases lt_or_gt_of_ne hc with hc | hc
  · -- ℓ と C の間で 0 と a の間にない：y 軸と P から離れる向きに，ℓ と平行な半直線
    have hxa : x ≠ a := by
      rintro rfl
      linarith
    rw [e x] at hc
    rcases lt_or_gt_of_ne h0 with hx | hx
    · have hxa' : x < a := by
        by_contra h
        push Not at h
        exact hR ⟨mem_uIoo_of_gt (lt_of_le_of_ne h (Ne.symm hxa)) hx, hl, by linarith [e x]⟩
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (-1, -(2 * a)))
        (by simp) (fun t ht ↦ ?_)
      rw [hS, e]
      simp only [mul_neg, mul_one]
      refine ⟨fun h ↦ ?_, fun h ↦ by linarith, by linarith⟩
      nlinarith [mul_nonneg ht (by linarith : 0 ≤ t - 2 * (x - a))]
    · have hxa' : a < x := by
        by_contra h
        push Not at h
        exact hR ⟨mem_uIoo_of_lt hx (lt_of_le_of_ne h hxa), hl, by linarith [e x]⟩
      refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (1, 2 * a))
        (by simp) (fun t ht ↦ ?_)
      rw [hS, e]
      simp only [mul_one]
      refine ⟨fun h ↦ ?_, fun h ↦ by linarith, by linarith⟩
      nlinarith [mul_nonneg ht (by linarith : 0 ≤ t + 2 * (x - a))]
  · -- C より上（ℓ より上）：上向きの半直線
    refine NyushiMath.not_isBounded_connectedComponentIn_of_ray (v := (0, 1)) (by simp)
      (fun t ht ↦ ?_)
    rw [hS]
    simp only [mul_zero, add_zero, mul_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith [tangent_le_f a x], h0⟩

/-- T = |a|³/3。 -/
theorem T_eq {a : ℝ} (ha : a ≠ 0) : T (a, f a) = |a| ^ 3 / 3 := by
  have hg : Continuous fun x : ℝ ↦ 2 * a * (x - a) + f a := by fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  rw [T, regionT_eq ha, uIcc, NyushiMath.area_between hg.measurable hf.measurable inf_le_sup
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

/-- g(q) = -q³/6 + q/2 の導関数は g'(q) = -(q + 1)(q - 1)/2。 -/
theorem hasDerivAt_g (q : ℝ) :
    HasDerivAt (fun q : ℝ ↦ -q ^ 3 / 6 + q / 2) (-(q + 1) * (q - 1) / 2) q := by
  have h : HasDerivAt (fun q : ℝ ↦ -q ^ 3 / 6 + q / 2) (-(↑3 * q ^ (3 - 1)) / 6 + 1 / 2) q :=
    ((hasDerivAt_pow 3 q).neg.div_const 6).add ((hasDerivAt_id' q).div_const 2)
  convert h using 1
  norm_num
  ring

/-- 0 ≤ q ≤ 1 で g'(q) ≥ 0 なので，g(q) = -q³/6 + q/2 は [0, 1] で増加する。 -/
theorem monotoneOn_g : MonotoneOn (fun q : ℝ ↦ -q ^ 3 / 6 + q / 2) (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) fun q hq ↦ ?_
  rw [interior_Icc] at hq
  rw [(hasDerivAt_g q).deriv]
  nlinarith [hq.1, hq.2]

/-- q ≥ 1 で g'(q) ≤ 0 なので，g(q) = -q³/6 + q/2 は [1, ∞) で減少する。 -/
theorem antitoneOn_g : AntitoneOn (fun q : ℝ ↦ -q ^ 3 / 6 + q / 2) (Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (by fun_prop) (by fun_prop) fun q hq ↦ ?_
  rw [interior_Ici] at hq
  rw [(hasDerivAt_g q).deriv]
  have hq : 1 < q := hq
  nlinarith

/-- 増減表より，q ≥ 0 で g(q) = -q³/6 + q/2 は q = 1 で最大値 g(1) = 1/3 をとる。 -/
theorem g_le_one_third {q : ℝ} (hq : 0 ≤ q) : -q ^ 3 / 6 + q / 2 ≤ 1 / 3 := by
  rcases le_total q 1 with h | h
  · have := monotoneOn_g ⟨hq, h⟩ ⟨zero_le_one, le_rfl⟩ h
    norm_num at this ⊢
    linarith
  · have := antitoneOn_g (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
    norm_num at this ⊢
    linarith

/-- S - T の最大値は 1/3。 -/
theorem main : IsGreatest ((fun P ↦ S P - T P) '' {P | IsP P}) (1 / 3) := by
  refine ⟨⟨(1, f 1), ⟨rfl, one_ne_zero⟩, ?_⟩, ?_⟩
  · simp only [S_eq one_ne_zero, T_eq one_ne_zero]
    norm_num
  · rintro _ ⟨⟨a, b⟩, ⟨hC, ha⟩, rfl⟩
    simp only [C, mem_ofPred_eq] at hC ha
    subst hC
    simp only [S_eq ha, T_eq ha]
    linarith [g_le_one_third (abs_nonneg a)]

namespace Alt.Factorization

/-- q ≥ 0 のとき q/2 - q³/6 ≤ 1/3：1/3 - (q/2 - q³/6) = (q - 1)²(q + 2)/6 ≥ 0。 -/
theorem le_one_third {q : ℝ} (hq : 0 ≤ q) : q ^ 3 / 6 + q / 2 - q ^ 3 / 3 ≤ 1 / 3 := by
  nlinarith [mul_nonneg (sq_nonneg (q - 1)) (by linarith : 0 ≤ q + 2)]

/-- 別解（因数分解）：S - T の最大値は 1/3。 -/
theorem main : IsGreatest ((fun P ↦ S P - T P) '' {P | IsP P}) (1 / 3) := by
  refine ⟨⟨(1, f 1), ⟨rfl, one_ne_zero⟩, ?_⟩, ?_⟩
  · simp only [S_eq one_ne_zero, T_eq one_ne_zero]
    norm_num
  · rintro _ ⟨⟨a, b⟩, ⟨hC, ha⟩, rfl⟩
    simp only [C, mem_ofPred_eq] at hC ha
    subst hC
    simp only [S_eq ha, T_eq ha]
    exact le_one_third (abs_nonneg a)

end Alt.Factorization

namespace Alt.Triangle

/-- S の図形と T の図形を合わせると，O，接線 ℓ と y 軸の交点 Q(0, -a² - 1)，P を頂点とする
三角形 OQP になる。 -/
theorem regionS_union_regionT {a : ℝ} (ha : a ≠ 0) :
    regionS (a, f a) ∪ regionT (a, f a) = convexHull ℝ {0, (0, -(a ^ 2 + 1)), (a, f a)} := by
  have hstrip : regionS (a, f a) ∪ regionT (a, f a) =
      {X | X.1 ∈ uIcc 0 a ∧ X.2 ∈ Icc (2 * a * (X.1 - a) + f a) ((a - 1 / a) * X.1)} := by
    rw [regionS_eq ha, regionT_eq ha]
    ext ⟨x, y⟩
    simp only [mem_union, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro (⟨hx, h₁, h₂⟩ | ⟨hx, h₁, h₂⟩)
      · exact ⟨hx, (tangent_le_f a x).trans h₁, h₂⟩
      · exact ⟨hx, h₁, h₂.trans (f_le_line ha hx)⟩
    · rintro ⟨hx, h₁, h₂⟩
      rcases le_total (f x) y with h | h
      · exact Or.inl ⟨hx, h, h₂⟩
      · exact Or.inr ⟨hx, h₁, h⟩
  rw [hstrip]
  apply Subset.antisymm
  · -- (x, y) = (1 - β - γ)O + βQ + γP，γ = x/a，β = (γ f(a) - y)/(a² + 1) と凸結合で書ける。
    rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩
    dsimp only at hx h₁ h₂
    have ha2 : 0 < a ^ 2 + 1 := by positivity
    set γ := x / a with hγ
    have hxγ : x = γ * a := by rw [hγ]; field_simp
    have hγ0 : 0 ≤ γ := by
      rcases mem_uIcc.1 hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact div_nonneg h0 (h0.trans h1)
      · exact div_nonneg_of_nonpos h1 (h0.trans h1)
    have h₂' : y ≤ γ * f a := by
      have e : γ * f a = (a - 1 / a) * x := by rw [hxγ, ← line_at_a ha]; ring
      linarith
    have h₁' : 2 * a ^ 2 * γ - a ^ 2 - 1 ≤ y := by
      have e : 2 * a * (x - a) + f a = 2 * a ^ 2 * γ - a ^ 2 - 1 := by rw [hxγ]; unfold f; ring
      linarith
    set β := (γ * f a - y) / (a ^ 2 + 1) with hβ
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) ha2.le
    have hαβγ : 0 ≤ 1 - β - γ := by
      have e : 1 - β - γ = ((a ^ 2 + 1) * (1 - γ) - γ * f a + y) / (a ^ 2 + 1) := by
        rw [hβ]; field_simp; ring
      rw [e]
      apply div_nonneg _ ha2.le
      unfold f
      linarith
    have := (convex_convexHull ℝ {(0 : ℝ × ℝ), (0, -(a ^ 2 + 1)), (a, f a)}).sum_mem
      (t := Finset.univ) (w := ![1 - β - γ, β, γ]) (z := ![0, (0, -(a ^ 2 + 1)), (a, f a)])
      (fun i _ ↦ by fin_cases i <;> simp [hαβγ, hβ0, hγ0])
      (by simp [Fin.sum_univ_three]; ring)
      (by simp [Fin.forall_fin_succ, subset_convexHull ℝ _ _])
    convert this using 1
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_zero, zero_add,
      Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk]
    rw [hβ, hxγ]
    ext
    · simp
    · simp only
      field_simp
      ring
  · -- 右辺は3頂点を含む凸集合。
    refine convexHull_min ?_ fun p ⟨hp, hp₁, hp₂⟩ q ⟨hq, hq₁, hq₂⟩ s t hs ht hst ↦ ?_
    · rintro X (rfl | rfl | rfl)
      · refine ⟨left_mem_uIcc, ?_, ?_⟩
        · simp only [Prod.fst_zero, Prod.snd_zero, f]
          nlinarith [sq_nonneg a]
        · simp
      · simp only [mem_ofPred_eq, left_mem_uIcc, mem_Icc, true_and]
        unfold f
        constructor <;> nlinarith [sq_nonneg a]
      · simp only [mem_ofPred_eq, right_mem_uIcc, mem_Icc, true_and, line_at_a ha]
        constructor <;> linarith
    · refine ⟨convex_uIcc 0 a hp hq hs ht hst, ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have e : 2 * a * (s * p.1 + t * q.1 - a) + f a =
            s * (2 * a * (p.1 - a) + f a) + t * (2 * a * (q.1 - a) + f a) := by
          linear_combination (2 * a ^ 2 - f a) * hst
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left hp₁ hs, mul_le_mul_of_nonneg_left hq₁ ht]
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        have e : (a - 1 / a) * (s * p.1 + t * q.1) =
            s * ((a - 1 / a) * p.1) + t * ((a - 1 / a) * q.1) := by ring
        rw [e]
        nlinarith [mul_le_mul_of_nonneg_left hp₂ hs, mul_le_mul_of_nonneg_left hq₂ ht]

/-- S の図形と T の図形の共通部分は放物線 C の弧なので，面積は 0。 -/
theorem volume_regionS_inter_regionT {a : ℝ} (ha : a ≠ 0) :
    volume (regionS (a, f a) ∩ regionT (a, f a)) = 0 := by
  have hf : Measurable f := by unfold f; fun_prop
  refine measure_mono_null ?_ (NyushiMath.volume_graph_on hf (measurableSet_uIcc (a := 0) (b := a)))
  rw [regionS_eq ha, regionT_eq ha]
  rintro ⟨x, y⟩ ⟨⟨hx, h₁, -⟩, -, -, h₂⟩
  exact ⟨hx, le_antisymm h₂ h₁⟩

/-- S + T は三角形 OQP の面積。 -/
theorem S_add_T {a : ℝ} (ha : a ≠ 0) :
    S (a, f a) + T (a, f a) =
      (volume (convexHull ℝ {(0 : ℝ × ℝ), (0, -(a ^ 2 + 1)), (a, f a)})).toReal := by
  have hfin : volume (convexHull ℝ {(0 : ℝ × ℝ), (0, -(a ^ 2 + 1)), (a, f a)}) ≠ ⊤ :=
    ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top.ne
  rw [← regionS_union_regionT ha] at hfin ⊢
  have hTm : MeasurableSet (regionT (a, f a)) := isClosed_closure.measurableSet
  have h := measure_union_add_inter (μ := volume) (regionS (a, f a)) hTm
  rw [volume_regionS_inter_regionT ha, add_zero] at h
  have hS : volume (regionS (a, f a)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono subset_union_left)
  have hT : volume (regionT (a, f a)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono subset_union_right)
  rw [S, T, ← ENNReal.toReal_add hS hT]
  exact congrArg ENNReal.toReal h.symm

/-- 三角形 OQP の面積は ½ OQ · |a| = |a|(a² + 1)/2。 -/
theorem area_OQP (a : ℝ) :
    (volume (convexHull ℝ {(0 : ℝ × ℝ), (0, -(a ^ 2 + 1)), (a, f a)})).toReal =
      |a| * (a ^ 2 + 1) / 2 := by
  rw [NyushiMath.area_triangle]
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, zero_mul, zero_sub]
  rw [show -(a * -(a ^ 2 + 1)) = a * (a ^ 2 + 1) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < a ^ 2 + 1)]

/-- S - T = (S + T) - 2T = |a|(a² + 1)/2 - 2|a|³/3 = -|a|³/6 + |a|/2。 -/
theorem S_sub_T {a : ℝ} (ha : a ≠ 0) : S (a, f a) - T (a, f a) = -|a| ^ 3 / 6 + |a| / 2 := by
  have h := S_add_T ha
  rw [area_OQP, ← sq_abs a] at h
  have hT := T_eq ha
  linear_combination h - 2 * hT

/-- 別解（三角形の面積）：S + T が三角形 OQP の面積であることから S - T = (S + T) - 2T と求めて，
S - T の最大値は 1/3。 -/
theorem main : IsGreatest ((fun P ↦ S P - T P) '' {P | IsP P}) (1 / 3) := by
  refine ⟨⟨(1, f 1), ⟨rfl, one_ne_zero⟩, ?_⟩, ?_⟩
  · simp only [S_sub_T one_ne_zero]
    norm_num
  · rintro _ ⟨⟨a, b⟩, ⟨hC, ha⟩, rfl⟩
    simp only [C, mem_ofPred_eq] at hC ha
    subst hC
    simp only [S_sub_T ha]
    exact g_le_one_third (abs_nonneg a)

end Alt.Triangle

end NyushiMath.Osaka.Y2025.Humanities.Problem03
