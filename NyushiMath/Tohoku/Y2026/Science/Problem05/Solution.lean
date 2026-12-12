module

public import Mathlib
import NyushiMath.Lib.Volume

/-!
# 東北大学 2026年度入試 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2026/Science/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2026.Science.Problem05

open MeasureTheory Set Real

/-- 曲線 C の x 座標 x = eᵗ cos t。 -/
noncomputable def xC (t : ℝ) : ℝ := exp t * cos t

/-- 曲線 C の y 座標 y = eᵗ sin t。 -/
noncomputable def yC (t : ℝ) : ℝ := exp t * sin t

/-- 曲線 C：点 (eᵗ cos t, eᵗ sin t)（0 ≤ t ≤ π/2）全体。 -/
noncomputable def curve : Set (ℝ × ℝ) := (fun t ↦ (xC t, yC t)) '' Icc 0 (π / 2)

/-- C の媒介変数 t に対応する点における接線：点 (x(t), y(t)) を通り，方向ベクトルが
(x'(t), y'(t)) の直線。 -/
noncomputable def tangent (t : ℝ) : Set (ℝ × ℝ) :=
  {X | deriv yC t * (X.1 - xC t) = deriv xC t * (X.2 - yC t)}

/-- 直線 L は y 軸と平行：L は x = c の形の直線。 -/
def IsVertical (L : Set (ℝ × ℝ)) : Prop := ∃ c, L = {X | X.1 = c}

/-- ℓ の条件：ℓ は曲線 C の y 軸に平行な接線。 -/
def IsVerticalTangent (ℓ : Set (ℝ × ℝ)) : Prop :=
  IsVertical ℓ ∧ ∃ t ∈ Icc 0 (π / 2), tangent t = ℓ

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {X | X.2 = 0}

/-- 曲線 C，直線 ℓ および x 軸で囲まれる図形 D：C，ℓ，x 軸のいずれの上にもない点のうち，
これらを横切らずに行ける範囲（C，ℓ，x 軸の和集合の補集合の連結成分）が有界であるもの全体。
境界は含めない（体積は変わらない）。 -/
def D (ℓ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | p ∉ curve ∪ ℓ ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (curve ∪ ℓ ∪ xAxis)ᶜ p)}

/-- D を x 軸の周りに1回転させてできる立体：D の点 (x, y) を x 軸の周りに角 θ だけ回転した点
(x, y cos θ, y sin θ) 全体。 -/
def solid (ℓ : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ p ∈ D ℓ, ∃ θ : ℝ, q = (p.1, p.2 * cos θ, p.2 * sin θ)}

/-- x'(t) = eᵗ(cos t - sin t)。 -/
theorem hasDerivAt_xC (t : ℝ) : HasDerivAt xC (exp t * (cos t - sin t)) t := by
  have : HasDerivAt (fun t ↦ exp t * cos t) (exp t * cos t + exp t * -sin t) t :=
    (hasDerivAt_exp t).mul (hasDerivAt_cos t)
  unfold xC
  convert this using 1
  ring

/-- y'(t) = eᵗ(sin t + cos t)。 -/
theorem hasDerivAt_yC (t : ℝ) : HasDerivAt yC (exp t * (sin t + cos t)) t := by
  have : HasDerivAt (fun t ↦ exp t * sin t) (exp t * sin t + exp t * cos t) t :=
    (hasDerivAt_exp t).mul (hasDerivAt_sin t)
  unfold yC
  convert this using 1
  ring

/-- x(t) は連続。 -/
theorem continuous_xC : Continuous xC := by
  unfold xC
  fun_prop

/-- y(t) は連続。 -/
theorem continuous_yC : Continuous yC := by
  unfold yC
  fun_prop

/-- 合成：cos t - sin t = √2 cos(t + π/4)。 -/
theorem cos_sub_sin (t : ℝ) : cos t - sin t = √2 * cos (t + π / 4) := by
  rw [cos_add, cos_pi_div_four, sin_pi_div_four]
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(cos t - sin t) / 2) * h

/-- 0 ≤ t < π/4 のとき cos t - sin t > 0。 -/
theorem cos_sub_sin_pos {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < π / 4) : 0 < cos t - sin t := by
  rw [cos_sub_sin]
  exact mul_pos (by positivity) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩)

/-- π/4 < t ≤ π/2 のとき cos t - sin t < 0。 -/
theorem cos_sub_sin_neg {t : ℝ} (h₀ : π / 4 < t) (h₁ : t ≤ π / 2) : cos t - sin t < 0 := by
  rw [cos_sub_sin]
  exact mul_neg_of_pos_of_neg (by positivity)
    (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos]))

/-- 0 ≤ t ≤ π/2 で cos t = sin t となるのは t = π/4 のときに限る。 -/
theorem eq_pi_div_four_of_cos_eq_sin {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) (h : cos t = sin t) :
    t = π / 4 := by
  rcases lt_trichotomy t (π / 4) with h' | h' | h'
  · linarith [cos_sub_sin_pos ht.1 h']
  · exact h'
  · linarith [cos_sub_sin_neg h' ht.2]

/-- 0 ≤ t ≤ π/2 のとき y'(t) = eᵗ(sin t + cos t) > 0。 -/
theorem deriv_yC_pos {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) : 0 < exp t * (sin t + cos t) := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [pi_pos, ht.2])
  have hc := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, ht.1], ht.2⟩
  have : 0 < sin t + cos t := by
    rcases hs.lt_or_eq with hs | hs
    · linarith
    · have := sin_sq_add_cos_sq t
      rw [← hs] at this
      nlinarith
  positivity

/-- x(π/4) = (√2/2)e^{π/4}。 -/
theorem xC_pi_div_four : xC (π / 4) = √2 / 2 * exp (π / 4) := by
  rw [xC, cos_pi_div_four]
  ring

/-- y(π/4) = (√2/2)e^{π/4}。 -/
theorem yC_pi_div_four : yC (π / 4) = √2 / 2 * exp (π / 4) := by
  rw [yC, sin_pi_div_four]
  ring

/-- x'(t) = 0，y'(t) ≠ 0 のとき，t に対応する点における接線は直線 x = x(t)。 -/
theorem tangent_eq_of_deriv {t : ℝ} (hx : deriv xC t = 0) (hy : deriv yC t ≠ 0) :
    tangent t = {X | X.1 = xC t} := by
  ext X
  simp only [tangent, hx, zero_mul, mem_ofPred_eq, mul_eq_zero, hy, false_or, sub_eq_zero]

/-- (1) 直線 ℓ の方程式は x = (√2/2) e^{π/4}。 -/
theorem part1 (ℓ : Set (ℝ × ℝ)) :
    IsVerticalTangent ℓ ↔ ℓ = {X | X.1 = √2 / 2 * exp (π / 4)} := by
  have hπ4 : π / 4 ∈ Icc 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  constructor
  · rintro ⟨⟨c, rfl⟩, t, ht, htan⟩
    -- 接線上の2点 (c, y(t))，(c, y(t) + 1) を比べて x'(t) = 0
    have h₁ : (c, yC t) ∈ tangent t := by rw [htan]; rfl
    have h₂ : (c, yC t + 1) ∈ tangent t := by rw [htan]; rfl
    simp only [tangent, mem_ofPred_eq, sub_self, mul_zero, add_sub_cancel_left, mul_one] at h₁ h₂
    have hx : deriv xC t = 0 := by rw [← h₂, h₁]
    rw [(hasDerivAt_xC t).deriv] at hx
    -- cos t = sin t より t = π/4
    have hcs : cos t = sin t :=
      sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left (exp_pos t).ne')
    obtain rfl := eq_pi_div_four_of_cos_eq_sin ht hcs
    -- y'(π/4) ≠ 0 より c = x(π/4)
    rw [(hasDerivAt_yC _).deriv] at h₁
    have hc : c = xC (π / 4) :=
      sub_eq_zero.1 ((mul_eq_zero.1 h₁).resolve_left (deriv_yC_pos hπ4).ne')
    rw [hc, xC_pi_div_four]
  · rintro rfl
    refine ⟨⟨_, rfl⟩, π / 4, hπ4, ?_⟩
    rw [tangent_eq_of_deriv, xC_pi_div_four]
    · rw [(hasDerivAt_xC _).deriv, cos_pi_div_four, sin_pi_div_four, sub_self, mul_zero]
    · rw [(hasDerivAt_yC _).deriv]
      exact (deriv_yC_pos hπ4).ne'

/-- 原始関数：F' = f のとき，I' = f であることと I = F + C（C は定数）であることは同値。 -/
theorem hasDerivAt_iff_eq_add_const {I F f : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (f t) t) :
    (∀ t, HasDerivAt I (f t) t) ↔ ∃ C, ∀ t, I t = F t + C := by
  constructor
  · intro hI
    -- (I - F)' = 0 だから I - F は定数
    have hd : ∀ t, HasDerivAt (fun t ↦ I t - F t) 0 t := fun t ↦ by
      simpa using (hI t).fun_sub (hF t)
    refine ⟨I 0 - F 0, fun t ↦ ?_⟩
    have := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) t 0
    linarith
  · rintro ⟨C, hC⟩ t
    rw [show I = fun t ↦ F t + C from funext hC]
    exact (hF t).add_const C

/-- α² + β² ≠ 0 のとき，(e^{αt}(α cos βt + β sin βt)/(α² + β²))' = e^{αt} cos βt。 -/
theorem hasDerivAt_I {α β : ℝ} (h : α ^ 2 + β ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (fun t ↦ exp (α * t) * (α * cos (β * t) + β * sin (β * t)) / (α ^ 2 + β ^ 2))
      (exp (α * t) * cos (β * t)) t := by
  have hl : HasDerivAt (fun t ↦ α * t) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hb : HasDerivAt (fun t ↦ β * t) β t := by simpa using (hasDerivAt_id t).const_mul β
  have := ((hl.exp).fun_mul (((hb.cos).const_mul α).fun_add ((hb.sin).const_mul β))).div_const
    (α ^ 2 + β ^ 2)
  convert this using 1
  field_simp
  ring

/-- α² + β² ≠ 0 のとき，(e^{αt}(α sin βt - β cos βt)/(α² + β²))' = e^{αt} sin βt。 -/
theorem hasDerivAt_J {α β : ℝ} (h : α ^ 2 + β ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (fun t ↦ exp (α * t) * (α * sin (β * t) - β * cos (β * t)) / (α ^ 2 + β ^ 2))
      (exp (α * t) * sin (β * t)) t := by
  have hl : HasDerivAt (fun t ↦ α * t) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hb : HasDerivAt (fun t ↦ β * t) β t := by simpa using (hasDerivAt_id t).const_mul β
  have := ((hl.exp).fun_mul (((hb.sin).const_mul α).fun_sub ((hb.cos).const_mul β))).div_const
    (α ^ 2 + β ^ 2)
  convert this using 1
  field_simp
  ring

/-- (2) I = ∫ e^{αt} cos βt dt = e^{αt}(α cos βt + β sin βt)/(α² + β²) + C，
J = ∫ e^{αt} sin βt dt = e^{αt}(α sin βt - β cos βt)/(α² + β²) + C（C は積分定数）。 -/
theorem part2 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (I J : ℝ → ℝ) :
    ((∀ t, HasDerivAt I (exp (α * t) * cos (β * t)) t) ↔
      ∃ C, ∀ t, I t =
        exp (α * t) * (α * cos (β * t) + β * sin (β * t)) / (α ^ 2 + β ^ 2) + C) ∧
    ((∀ t, HasDerivAt J (exp (α * t) * sin (β * t)) t) ↔
      ∃ C, ∀ t, J t =
        exp (α * t) * (α * sin (β * t) - β * cos (β * t)) / (α ^ 2 + β ^ 2) + C) := by
  have h : α ^ 2 + β ^ 2 ≠ 0 := (add_pos (pow_pos hα 2) (pow_pos hβ 2)).ne'
  exact ⟨hasDerivAt_iff_eq_add_const (hasDerivAt_I h),
    hasDerivAt_iff_eq_add_const (hasDerivAt_J h)⟩

/-- x(0) = 1。 -/
theorem xC_zero : xC 0 = 1 := by simp [xC]

/-- y(0) = 0。 -/
theorem yC_zero : yC 0 = 0 := by simp [yC]

/-- y(π/4) = x(π/4)：接点は直線 y = x 上にある。 -/
theorem yC_pi_div_four_eq : yC (π / 4) = xC (π / 4) := by
  rw [xC_pi_div_four, yC_pi_div_four]

/-- 0 ≤ t ≤ π/4 で x は増加（x' > 0）。 -/
theorem strictMonoOn_xC : StrictMonoOn xC (Icc 0 (π / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_xC.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_xC t).deriv]
  exact mul_pos (exp_pos t) (cos_sub_sin_pos ht.1.le ht.2)

/-- π/4 ≤ t ≤ π/2 で x は減少（x' < 0）。 -/
theorem strictAntiOn_xC : StrictAntiOn xC (Icc (π / 4) (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_xC.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_xC t).deriv]
  exact mul_neg_of_pos_of_neg (exp_pos t) (cos_sub_sin_neg ht.1 ht.2.le)

/-- 0 ≤ t ≤ π/2 で y は増加（y' > 0）。 -/
theorem strictMonoOn_yC : StrictMonoOn yC (Icc 0 (π / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_yC.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_yC t).deriv]
  exact deriv_yC_pos (Ioo_subset_Icc_self ht)

/-- 0 ≤ t ≤ π/2 で x(t) ≤ x(π/4)（x は t = π/4 で最大）。 -/
theorem xC_le {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) : xC t ≤ xC (π / 4) := by
  have hπ := pi_pos
  rcases le_total t (π / 4) with h | h
  · exact strictMonoOn_xC.monotoneOn ⟨ht.1, h⟩ ⟨by positivity, le_rfl⟩ h
  · exact strictAntiOn_xC.antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, ht.2⟩ h

/-- 0 ≤ t ≤ π/2 で x(t) ≥ 0。 -/
theorem xC_nonneg {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) : 0 ≤ xC t :=
  mul_nonneg (exp_pos t).le (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, ht.1], ht.2⟩)

/-- 0 ≤ t ≤ π/2 で y(t) ≥ 0。 -/
theorem yC_nonneg {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) : 0 ≤ yC t :=
  mul_nonneg (exp_pos t).le (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [pi_pos, ht.2]))

/-- 0 ≤ t ≤ π/4 で x(t) ≥ x(0) = 1。 -/
theorem one_le_xC {t : ℝ} (ht : t ∈ Icc 0 (π / 4)) : 1 ≤ xC t := by
  rw [← xC_zero]
  exact strictMonoOn_xC.monotoneOn ⟨le_rfl, by positivity⟩ ht ht.1

/-- 1 ≤ x ≤ x(π/4) のとき，x = x(u) となる u が 0 ≤ u ≤ π/4 にある（中間値の定理）。 -/
theorem exists_xC_eq_lower {x : ℝ} (hx : x ∈ Icc 1 (xC (π / 4))) :
    ∃ u ∈ Icc 0 (π / 4), xC u = x := by
  rw [← xC_zero] at hx
  exact intermediate_value_Icc (by positivity) continuous_xC.continuousOn hx

/-- 0 ≤ x ≤ x(π/4) のとき，x = x(u) となる u が π/4 ≤ u ≤ π/2 にある（中間値の定理）。 -/
theorem exists_xC_eq_upper {x : ℝ} (hx : x ∈ Icc 0 (xC (π / 4))) :
    ∃ u ∈ Icc (π / 4) (π / 2), xC u = x := by
  have h0 : xC (π / 2) = 0 := by simp [xC]
  rw [← h0] at hx
  exact intermediate_value_Icc' (by linarith [pi_pos]) continuous_xC.continuousOn hx

/-- C の 0 ≤ t ≤ π/4 の部分は x の関数 y = g(x)（1 ≤ x ≤ x(π/4)）のグラフで，g は連続にとれる。
x を [0, π/4] の外へ傾き 1 で延ばした狭義増加関数の逆関数を使う。 -/
theorem exists_g : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc 0 (π / 4), g (xC t) = yC t := by
  have hπ := pi_pos
  -- [0, π/4] への押し込み c
  let c : ℝ → ℝ := fun t ↦ max 0 (min t (π / 4))
  have hcc : Continuous c := by fun_prop
  have hc_mem (t : ℝ) : c t ∈ Icc 0 (π / 4) :=
    ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
  have hc_of {t : ℝ} (ht : t ∈ Icc 0 (π / 4)) : c t = t := by
    simp only [c, min_eq_left ht.2, max_eq_right ht.1]
  -- E(t) = x(c(t)) + (t - c(t)) は x の延長で，連続な狭義増加の全射
  let E : ℝ → ℝ := fun t ↦ xC (c t) + (t - c t)
  have hE : Continuous E := (continuous_xC.comp hcc).add (continuous_id.sub hcc)
  have hEmono : StrictMono E := by
    intro s t hst
    have hcs : c s ≤ c t := max_le_max le_rfl (min_le_min hst.le le_rfl)
    have hd : s - c s ≤ t - c t := by
      simp only [c, max_def, min_def]
      split_ifs <;> linarith
    rcases hcs.lt_or_eq with h | h
    · have := strictMonoOn_xC (hc_mem s) (hc_mem t) h
      simp only [E]
      linarith
    · simp only [E]
      rw [h]
      linarith
  have hE_le (t : ℝ) : E t ≤ xC (π / 4) + t := by
    have := xC_le ⟨(hc_mem t).1, (hc_mem t).2.trans (by linarith)⟩
    simp only [E]
    linarith [(hc_mem t).1]
  have hE_ge (t : ℝ) : 1 + t - π / 4 ≤ E t := by
    have := one_le_xC (hc_mem t)
    simp only [E]
    linarith [(hc_mem t).2]
  have hEsurj : Function.Surjective E := by
    intro u
    have hu : u ∈ uIcc (E (u - xC (π / 4))) (E (u - 1 + π / 4)) :=
      mem_uIcc.2 (Or.inl ⟨by linarith [hE_le (u - xC (π / 4))],
        by linarith [hE_ge (u - 1 + π / 4)]⟩)
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hE.continuousOn hu
    exact ⟨t, ht⟩
  let e := StrictMono.orderIsoOfSurjective E hEmono hEsurj
  refine ⟨fun x ↦ yC (e.symm x), continuous_yC.comp e.symm.continuous, fun t ht ↦ ?_⟩
  have hEt : E t = xC t := by simp only [E, hc_of ht, sub_self, add_zero]
  change yC (e.symm (xC t)) = yC t
  rw [← hEt, StrictMono.orderIsoOfSurjective_symm_apply_self]

/-- 連続な2曲線 y = u(x)，y = v(x)（a < x < b で u < v）で挟まれた a < x < b の部分は連結。 -/
theorem isPreconnected_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x) :
    IsPreconnected (regionBetween u v (Set.Ioo a b)) := by
  have : regionBetween u v (Set.Ioo a b) =
      (fun q : ℝ × ℝ ↦ (q.1, u q.1 + q.2 * (v q.1 - u q.1))) '' (Set.Ioo a b ×ˢ Set.Ioo 0 1) := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hx, h₁, h₂⟩
      have hd : 0 < v x - u x := by linarith
      refine ⟨(x, (y - u x) / (v x - u x)), ⟨hx, div_pos (by linarith) hd, ?_⟩, ?_⟩
      · rw [div_lt_one hd]
        linarith
      · simp only [Prod.mk.injEq, true_and]
        rw [div_mul_cancel₀ _ hd.ne']
        ring
    · rintro ⟨⟨x', t⟩, ⟨hx, ht₀, ht₁⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hd := huv x' hx
      refine ⟨hx, ?_, ?_⟩
      · nlinarith
      · nlinarith
  rw [this]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

/-- 連続な2曲線で挟まれた a < x < b の部分は有界。 -/
theorem isBounded_regionBetween {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (a b : ℝ) :
    Bornology.IsBounded (regionBetween u v (Set.Ioo a b)) := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hv.continuousOn
  refine ((Metric.isBounded_Icc a b).prod (Metric.isBounded_Icc (-C₁) C₂)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩
  have hx' := Set.Ioo_subset_Icc_self hx
  have e₁ := hC₁ x hx'
  have e₂ := hC₂ x hx'
  rw [Real.norm_eq_abs, abs_le] at e₁ e₂
  exact Set.mk_mem_prod hx' ⟨by linarith, by linarith⟩

/-- S 上の点を除いた集合で p を含む連結成分は，p を含む領域 R（連続な2曲線 y = u(x)，y = v(x) で
挟まれた a < x < b の部分）に一致する。ただし R は S と交わらず，R に境界を加えた部分のうち R に
入らない点はすべて S 上にあるとする。 -/
theorem connectedComponentIn_eq_regionBetween {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) {a b : ℝ} (huv : ∀ x ∈ Set.Ioo a b, u x < v x)
    (hRS : regionBetween u v (Set.Ioo a b) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Set.Icc a b → q.2 ∈ Set.Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Set.Ioo a b))
    {p : ℝ × ℝ} (hp : p ∈ regionBetween u v (Set.Ioo a b)) :
    connectedComponentIn Sᶜ p = regionBetween u v (Set.Ioo a b) := by
  let K : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Icc a b ∧ q.2 ∈ Set.Icc (u q.1) (v q.1)}
  have hRo : IsOpen (regionBetween u v (Set.Ioo a b)) :=
    (isOpen_Ioo.preimage continuous_fst).inter
      ((isOpen_lt (hu.comp continuous_fst) continuous_snd).inter
        (isOpen_lt continuous_snd (hv.comp continuous_fst)))
  have hKc : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hu.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd (hv.comp continuous_fst)))
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hRo hKc.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 fun q hq ↦
        ⟨Set.Ioo_subset_Icc_self hq.1, hq.2.1.le, hq.2.2.le⟩)
      (fun q hq ↦ by
        by_cases hqK : q ∈ K
        · exact Or.inl (hKS q hqK.1 hqK.2 (connectedComponentIn_subset _ _ hq))
        · exact Or.inr hqK)
      ⟨p, mem_connectedComponentIn (hRS hp), hp⟩
  · exact (isPreconnected_regionBetween hu hv huv).subset_connectedComponentIn hp hRS

/-- S 上にない点 p から伸びる半直線 {p + tv | t ≥ 0}（v ≠ 0）が S と交わらなければ，S 上の点を
除いた集合で p を含む連結成分は有界でない。 -/
theorem not_isBounded_of_ray {S : Set (ℝ × ℝ)} {p v : ℝ × ℝ} (hv : v ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → (p.1 + t * v.1, p.2 + t * v.2) ∉ S) :
    ¬ Bornology.IsBounded (connectedComponentIn Sᶜ p) := by
  intro hb
  have hray (t : ℝ) : p + t • v = (p.1 + t * v.1, p.2 + t * v.2) := by ext <;> simp
  have hsub : (fun t : ℝ ↦ p + t • v) '' Set.Ici 0 ⊆ connectedComponentIn Sᶜ p := by
    apply IsPreconnected.subset_connectedComponentIn
    · exact isPreconnected_Ici.image _ (by fun_prop)
    · exact ⟨0, Set.mem_Ici.2 le_rfl, by simp⟩
    · rintro _ ⟨t, ht, rfl⟩
      change p + t • v ∉ S
      rw [hray]
      exact h t ht
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hb.subset hsub)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hp : ‖p‖ ≤ C := by simpa using hC _ ⟨0, Set.mem_Ici.2 le_rfl, rfl⟩
  have ht : 0 ≤ (C + ‖p‖ + 1) / ‖v‖ := div_nonneg (by linarith [norm_nonneg p]) hv'.le
  have h₁ := hC _ ⟨_, ht, rfl⟩
  have h₂ := norm_sub_le (p + ((C + ‖p‖ + 1) / ‖v‖) • v) p
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hv'.ne'] at h₂
  linarith

/-- 1 ≤ x ≤ x(π/4) のとき，x = x(u)（0 ≤ u ≤ π/4）で g(x) = y(u)。 -/
theorem exists_eq_of_g {g : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 (π / 4), g (xC t) = yC t) {x : ℝ}
    (hx : x ∈ Icc 1 (xC (π / 4))) : ∃ u ∈ Icc 0 (π / 4), xC u = x ∧ g x = yC u := by
  obtain ⟨u, hu, rfl⟩ := exists_xC_eq_lower hx
  exact ⟨u, hu, rfl, hg u hu⟩

/-- 0 ≤ u ≤ π/4 なら 0 ≤ u ≤ π/2。 -/
theorem mem_Icc_pi_div_two {u : ℝ} (hu : u ∈ Icc 0 (π / 4)) : u ∈ Icc 0 (π / 2) :=
  ⟨hu.1, hu.2.trans (by linarith [pi_pos])⟩

/-- 1 ≤ x ≤ x(π/4) で 0 ≤ g(x) ≤ x(π/4)。 -/
theorem g_bound {g : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 (π / 4), g (xC t) = yC t) {x : ℝ}
    (hx : x ∈ Icc 1 (xC (π / 4))) : 0 ≤ g x ∧ g x ≤ xC (π / 4) := by
  obtain ⟨u, hu, -, hgu⟩ := exists_eq_of_g hg hx
  rw [hgu, ← yC_pi_div_four_eq]
  exact ⟨yC_nonneg (mem_Icc_pi_div_two hu), strictMonoOn_yC.monotoneOn
    (mem_Icc_pi_div_two hu) ⟨by positivity, by linarith [pi_pos]⟩ hu.2⟩

/-- 図形 D：C，ℓ: x = x(π/4)，x 軸で囲まれる図形は，1 < x < x(π/4) で 0 < y < g(x) の部分。 -/
theorem D_eq {g : ℝ → ℝ} (hgc : Continuous g) (hg : ∀ t ∈ Icc 0 (π / 4), g (xC t) = yC t) :
    D {X | X.1 = xC (π / 4)} = regionBetween (fun _ ↦ 0) g (Ioo 1 (xC (π / 4))) := by
  have hπ := pi_pos
  have hπ4 : π / 4 ∈ Icc 0 (π / 2) := ⟨by positivity, by linarith⟩
  set a := xC (π / 4) with ha_def
  have ha1 : 1 ≤ a := one_le_xC ⟨by positivity, le_rfl⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hpS, hb⟩
    by_contra hR
    have hc : (x, y) ∉ curve := fun h ↦ hpS (Or.inl (Or.inl h))
    have hl : x ≠ a := fun h ↦ hpS (Or.inl (Or.inr h))
    have hy : y ≠ 0 := fun h ↦ hpS (Or.inr h)
    rcases lt_or_gt_of_ne hy with hy | hy
    · -- x 軸より下：下向きの半直線
      refine not_isBounded_of_ray (v := (0, -1)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
      rcases hq with (⟨s, hs, hseq⟩ | hq) | hq
      · simp only [Prod.mk.injEq] at hseq
        linarith [yC_nonneg hs]
      · exact hl hq
      · change y + -t = 0 at hq
        linarith
    rcases lt_or_gt_of_ne hl with hx | hx
    · rcases le_or_gt x 0 with hx0 | hx0
      · -- y 軸より左（y 軸上を含む）：左向きの半直線
        refine not_isBounded_of_ray (v := (-1, 0)) (by simp) (fun t ht hq ↦ ?_) hb
        simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
        rcases hq with (⟨s, hs, hseq⟩ | hq) | hq
        · simp only [Prod.mk.injEq] at hseq
          have := xC_nonneg hs
          have ht0 : t = 0 := by linarith
          subst ht0
          exact hc ⟨s, hs, by simp only [Prod.mk.injEq]; constructor <;> linarith⟩
        · change x + -t = a at hq
          linarith
        · change y = 0 at hq
          linarith
      -- 0 < x < x(π/4)：上側の弧（π/4 ≤ t ≤ π/2）で x = x(t₁) となる t₁ をとる
      obtain ⟨t₁, ht₁, hxt₁⟩ := exists_xC_eq_upper ⟨hx0.le, hx.le⟩
      have ht₁' : t₁ ∈ Icc 0 (π / 2) := ⟨by linarith [ht₁.1], ht₁.2⟩
      rcases lt_trichotomy y (yC t₁) with hyt | hyt | hyt
      · -- y < y(t₁)：左向きの半直線
        refine not_isBounded_of_ray (v := (-1, 0)) (by simp) (fun t ht hq ↦ ?_) hb
        simp only [mul_zero, add_zero, mul_neg, mul_one] at hq
        rcases hq with (⟨s, hs, hseq⟩ | hq) | hq
        · simp only [Prod.mk.injEq] at hseq
          obtain ⟨hxs, hys⟩ := hseq
          -- y(s) = y < y(t₁) より s < t₁
          have hst : s < t₁ := by
            by_contra h
            push Not at h
            linarith [strictMonoOn_yC.monotoneOn ht₁' hs h]
          rcases le_or_gt (π / 4) s with hs4 | hs4
          · have := strictAntiOn_xC ⟨hs4, hs.2⟩ ht₁ hst
            linarith
          · -- s < π/4：x ≤ x(s) を示せば t = 0 で，(x, y) が C 上にあることになる
            have hs4' : s ∈ Icc 0 (π / 4) := ⟨hs.1, hs4.le⟩
            have hxs' : x ≤ xC s := by
              rcases le_or_gt x 1 with hx1 | hx1
              · linarith [one_le_xC hs4']
              · obtain ⟨u, hu, hxu, hgu⟩ := exists_eq_of_g hg ⟨hx1.le, hx.le⟩
                have hgy : g x ≤ y := by
                  by_contra h
                  push Not at h
                  exact hR ⟨⟨hx1, hx⟩, hy, h⟩
                have hus : u ≤ s := (strictMonoOn_yC.le_iff_le (mem_Icc_pi_div_two hu) hs).1
                  (by linarith)
                have := strictMonoOn_xC.monotoneOn hu hs4' hus
                linarith
            have ht0 : t = 0 := by linarith
            subst ht0
            exact hc ⟨s, hs, by simp only [Prod.mk.injEq]; constructor <;> linarith⟩
        · change x + -t = a at hq
          linarith
        · change y = 0 at hq
          linarith
      · exact hc ⟨t₁, ht₁', by simp only [hxt₁, hyt]⟩
      · -- y > y(t₁)：上向きの半直線
        refine not_isBounded_of_ray (v := (0, 1)) (by simp) (fun t ht hq ↦ ?_) hb
        simp only [mul_zero, add_zero, mul_one] at hq
        rcases hq with (⟨s, hs, hseq⟩ | hq) | hq
        · simp only [Prod.mk.injEq] at hseq
          obtain ⟨hxs, hys⟩ := hseq
          -- x(s) = x = x(t₁) より s ≤ t₁
          have hst : s ≤ t₁ := by
            by_contra h
            push Not at h
            have := strictAntiOn_xC ht₁ ⟨by linarith [ht₁.1], hs.2⟩ h
            linarith
          linarith [strictMonoOn_yC.monotoneOn hs ht₁' hst]
        · exact hl hq
        · change y + t = 0 at hq
          linarith
    · -- x > x(π/4)：右向きの半直線
      refine not_isBounded_of_ray (v := (1, 0)) (by simp) (fun t ht hq ↦ ?_) hb
      simp only [mul_zero, add_zero, mul_one] at hq
      rcases hq with (⟨s, hs, hseq⟩ | hq) | hq
      · simp only [Prod.mk.injEq] at hseq
        linarith [xC_le hs]
      · change x + t = a at hq
        linarith
      · change y = 0 at hq
        linarith
  · intro hp
    have huv : ∀ x ∈ Ioo 1 a, (fun _ ↦ (0 : ℝ)) x < g x := by
      intro x hx
      obtain ⟨u, hu, hxu, hgu⟩ := exists_eq_of_g hg ⟨hx.1.le, hx.2.le⟩
      have hu0 : 0 < u := by
        rcases hu.1.lt_or_eq with h | h
        · exact h
        · rw [← h, xC_zero] at hxu
          linarith [hx.1]
      change 0 < g x
      rw [hgu, ← yC_zero]
      exact strictMonoOn_yC ⟨le_rfl, by positivity⟩ (mem_Icc_pi_div_two hu) hu0
    have hRS : regionBetween (fun _ ↦ 0) g (Ioo 1 a) ⊆ (curve ∪ {X | X.1 = a} ∪ xAxis)ᶜ := by
      rintro ⟨x, y⟩ ⟨hx, h₁, h₂⟩ ((⟨s, hs, hseq⟩ | h) | h)
      · simp only [Prod.mk.injEq] at hseq
        obtain ⟨hxs, hys⟩ := hseq
        obtain ⟨u, hu, hxu, hgu⟩ := exists_eq_of_g hg ⟨hx.1.le, hx.2.le⟩
        change y < g x at h₂
        rcases le_or_gt s (π / 4) with hs4 | hs4
        · rw [← hxs, hg s ⟨hs.1, hs4⟩] at h₂
          linarith
        · -- s > π/4 なら y = y(s) > y(π/4) ≥ y(u) = g(x)
          have h₃ := strictMonoOn_yC hπ4 hs hs4
          have h₄ := strictMonoOn_yC.monotoneOn (mem_Icc_pi_div_two hu) hπ4 hu.2
          linarith
      · change x = a at h
        linarith [hx.2]
      · change y = 0 at h
        change 0 < y at h₁
        linarith
    have hKS : ∀ q : ℝ × ℝ, q.1 ∈ Icc 1 a → q.2 ∈ Icc ((fun _ ↦ (0 : ℝ)) q.1) (g q.1) →
        q ∈ (curve ∪ {X | X.1 = a} ∪ xAxis)ᶜ → q ∈ regionBetween (fun _ ↦ 0) g (Ioo 1 a) := by
      rintro ⟨x, y⟩ ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ hq
      change 0 ≤ y at hy₁
      change y ≤ g x at hy₂
      have hy : y ≠ 0 := fun h ↦ hq (Or.inr h)
      have hl : x ≠ a := fun h ↦ hq (Or.inl (Or.inr h))
      obtain ⟨u, hu, hxu, hgu⟩ := exists_eq_of_g hg ⟨hx₁, hx₂⟩
      simp only at hx₁ hx₂ hxu hgu
      have hyg : y ≠ g x := fun h ↦ hq (Or.inl (Or.inl
        ⟨u, mem_Icc_pi_div_two hu, by simp only [hxu, h, hgu]⟩))
      have hx1 : x ≠ 1 := by
        rintro rfl
        have hu0 : u = 0 :=
          strictMonoOn_xC.injOn hu ⟨le_rfl, by positivity⟩ (by rw [hxu, xC_zero])
        rw [hgu, hu0, yC_zero] at hy₂
        exact hy (le_antisymm hy₂ hy₁)
      exact ⟨⟨lt_of_le_of_ne hx₁ hx1.symm, lt_of_le_of_ne hx₂ hl⟩, lt_of_le_of_ne hy₁ hy.symm,
        lt_of_le_of_ne hy₂ hyg⟩
    refine ⟨hRS hp, ?_⟩
    rw [connectedComponentIn_eq_regionBetween continuous_const hgc huv hRS hKS hp]
    exact isBounded_regionBetween continuous_const hgc _ _

/-- c ≥ 0 のとき，中心を除いた開円板 0 < y² + z² < c² の面積は πc²。 -/
theorem volume_punctured_disk {c : ℝ} (hc : 0 ≤ c) :
    volume {w : ℝ × ℝ | 0 < w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 < c ^ 2} =
      ENNReal.ofReal (π * c ^ 2) := by
  rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
  have hset : Complex.measurableEquivRealProd ⁻¹'
      {w : ℝ × ℝ | 0 < w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 < c ^ 2} =
      Metric.ball 0 c \ {0} := by
    ext z
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [mem_preimage, Complex.measurableEquivRealProd_apply, mem_ofPred_eq, mem_sdiff,
      Metric.mem_ball, dist_zero_right, mem_singleton_iff, hz]
    rw [sq_lt_sq₀ (norm_nonneg z) hc, and_comm, sq_pos_iff, norm_ne_zero_iff]
  rw [hset, measure_sdiff_null (measure_singleton 0), Complex.volume_ball,
    ← ENNReal.ofReal_pow hc, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- D を x 軸の周りに1回転させてできる立体は，1 < x < x(π/4) で x 軸からの距離 √(y² + z²) が
0 より大きく g(x) より小さい点全体。 -/
theorem solid_eq {g : ℝ → ℝ} (hgc : Continuous g) (hg : ∀ t ∈ Icc 0 (π / 4), g (xC t) = yC t) :
    solid {X | X.1 = xC (π / 4)} = {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo 1 (xC (π / 4)) ∧
      0 < q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < g q.1 ^ 2} := by
  ext ⟨x, w₁, w₂⟩
  simp only [solid, D_eq hgc hg]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv₀, hv₁⟩, θ, he⟩
    simp only [Prod.mk.injEq] at he
    rw [he.1, he.2.1, he.2.2]
    change 0 < v at hv₀
    change v < g u at hv₁
    have hsq : (v * cos θ) ^ 2 + (v * sin θ) ^ 2 = v ^ 2 := by
      linear_combination v ^ 2 * sin_sq_add_cos_sq θ
    refine ⟨hu, ?_, ?_⟩
    · rw [hsq]
      positivity
    · rw [hsq]
      exact pow_lt_pow_left₀ hv₁ hv₀.le two_ne_zero
  · rintro ⟨hx, h₀, h₁⟩
    simp only at hx h₀ h₁
    -- ρ = √(y² + z²) とおき，(y, z) = (ρ cos θ, ρ sin θ) と表す
    set ρ := √(w₁ ^ 2 + w₂ ^ 2) with hρ
    have hρ2 : w₁ ^ 2 + w₂ ^ 2 = ρ ^ 2 := (sq_sqrt h₀.le).symm
    have hρ0 : 0 < ρ := sqrt_pos.2 h₀
    obtain ⟨θ, hθ₁, hθ₂⟩ := NyushiMath.exists_polar hρ2
    have hg0 : 0 ≤ g x := (g_bound hg (Ioo_subset_Icc_self hx)).1
    refine ⟨(x, ρ), ⟨hx, hρ0, ?_⟩, θ, by rw [hθ₁, hθ₂]⟩
    change ρ < g x
    rw [hρ2] at h₁
    exact lt_of_pow_lt_pow_left₀ 2 hg0 h₁

/-- 回転体の体積は π∫_1^{x(π/4)} g(x)² dx（断面は中心を除いた半径 g(x) の円板）。 -/
theorem volume_solid {g : ℝ → ℝ} (hgc : Continuous g)
    (hg : ∀ t ∈ Icc 0 (π / 4), g (xC t) = yC t) :
    (volume (solid {X | X.1 = xC (π / 4)})).toReal =
      ∫ x in 1..xC (π / 4), π * g x ^ 2 := by
  have hπ := pi_pos
  set a := xC (π / 4) with ha_def
  have ha1 : 1 ≤ a := one_le_xC ⟨by positivity, le_rfl⟩
  rw [solid_eq hgc hg]
  set S := {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo 1 a ∧
    0 < q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < g q.1 ^ 2} with hS
  have hsq : Continuous fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
  have hSm : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const hsq.measurable).inter
        (measurableSet_lt hsq.measurable ((hgc.measurable.comp measurable_fst).pow_const 2)))
  have hSb : Bornology.IsBounded S := by
    refine ((Metric.isBounded_Icc 1 a).prod
      ((Metric.isBounded_Icc (-a) a).prod (Metric.isBounded_Icc (-a) a))).subset ?_
    rintro ⟨x, w₁, w₂⟩ ⟨hx, h₀, h₁⟩
    obtain ⟨hg0, hga⟩ := g_bound hg (Ioo_subset_Icc_self hx)
    have : g x ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hg0 hga 2
    refine ⟨Ioo_subset_Icc_self hx, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  rw [NyushiMath.volume_eq_integral_slice hSm hSb ha1 fun q hq ↦ Ioo_subset_Icc_self hq.1,
    intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le ha1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  have hslice : {w : ℝ × ℝ | (x, w) ∈ S} =
      {w : ℝ × ℝ | 0 < w.1 ^ 2 + w.2 ^ 2 ∧ w.1 ^ 2 + w.2 ^ 2 < g x ^ 2} := by
    ext w
    simp only [hS, mem_ofPred_eq, hx, true_and]
  rw [hslice, volume_punctured_disk (g_bound hg (Ioo_subset_Icc_self hx)).1,
    ENNReal.toReal_ofReal (by positivity)]

/-- 置換積分 x = x(t)：π∫_1^{x(π/4)} g(x)² dx = π∫_0^{π/4} y(t)² x'(t) dt。 -/
theorem integral_subst {g : ℝ → ℝ} (hgc : Continuous g)
    (hg : ∀ t ∈ Icc 0 (π / 4), g (xC t) = yC t) :
    ∫ x in 1..xC (π / 4), π * g x ^ 2 =
      ∫ t in 0..π / 4, π * yC t ^ 2 * (exp t * (cos t - sin t)) := by
  have hπ := pi_pos
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 4) (f := xC)
    (g := fun x ↦ π * g x ^ 2) (fun t _ ↦ hasDerivAt_xC t) (by fun_prop) (by fun_prop)
  rw [xC_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le (by positivity)] at ht
  simp only [Function.comp_apply, hg t ht]

/-- 3倍角・積和の公式で次数を下げる：
π y(t)² x'(t) = (π/4)(e^{3t} cos t - 3e^{3t} sin t - e^{3t} cos 3t + e^{3t} sin 3t)。 -/
theorem integrand_eq (t : ℝ) :
    π * yC t ^ 2 * (exp t * (cos t - sin t)) =
      π / 4 * (exp (3 * t) * cos (1 * t) - 3 * (exp (3 * t) * sin (1 * t)) -
        exp (3 * t) * cos (3 * t) + exp (3 * t) * sin (3 * t)) := by
  have he : exp (3 * t) = exp t ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he, one_mul, cos_three_mul, sin_three_mul, yC]
  linear_combination π * exp t ^ 3 * cos t * sin_sq_add_cos_sq t

/-- (2) の結果（α = 3，β = 1, 3）を使って，
π∫_0^{π/4} y(t)² x'(t) dt = (√2 e^{3π/4} - 4)π/60。 -/
theorem integral_value :
    ∫ t in 0..π / 4, π * yC t ^ 2 * (exp t * (cos t - sin t)) =
      (√2 * exp (3 * π / 4) - 4) * π / 60 := by
  have h₁ : (3 : ℝ) ^ 2 + 1 ^ 2 ≠ 0 := by norm_num
  have h₃ : (3 : ℝ) ^ 2 + 3 ^ 2 ≠ 0 := by norm_num
  simp_rw [integrand_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
    ((((hasDerivAt_I h₁ t).fun_sub ((hasDerivAt_J h₁ t).const_mul 3)).fun_sub
      (hasDerivAt_I h₃ t)).fun_add (hasDerivAt_J h₃ t)).const_mul (π / 4))
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hc : cos (3 * (π / 4)) = -(√2 / 2) := by
    rw [show 3 * (π / 4) = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  have hs : sin (3 * (π / 4)) = √2 / 2 := by
    rw [show 3 * (π / 4) = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
  simp only [one_mul, mul_zero, exp_zero, cos_zero, sin_zero, cos_pi_div_four, sin_pi_div_four,
    hc, hs]
  rw [show 3 * π / 4 = 3 * (π / 4) by ring]
  ring

/-- (3) D を x 軸の周りに1回転させてできる立体の体積は V = (√2 e^{3π/4} - 4)π/60。 -/
theorem part3 (ℓ : Set (ℝ × ℝ)) (hℓ : IsVerticalTangent ℓ) :
    (volume (solid ℓ)).toReal = (√2 * exp (3 * π / 4) - 4) * π / 60 := by
  obtain rfl := (part1 ℓ).1 hℓ
  obtain ⟨g, hgc, hg⟩ := exists_g
  rw [← xC_pi_div_four, volume_solid hgc hg, integral_subst hgc hg, integral_value]

namespace Alt.Complex

/-- z ≠ 0 のとき，(e^{zt}/z)' = e^{zt}（t は実数）。 -/
theorem hasDerivAt_cexp_div {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (z * t) / z) (Complex.exp (z * t)) t := by
  have h : HasDerivAt (fun t : ℝ ↦ z * (t : ℂ)) (z * 1) t :=
    ((hasDerivAt_id t).ofReal_comp).const_mul z
  convert (h.cexp).div_const z using 1
  field_simp

/-- z = α + βi のとき，e^{zt} の実部は e^{αt} cos βt，虚部は e^{αt} sin βt。 -/
theorem cexp_re_im (α β t : ℝ) :
    (Complex.exp ((α + β * Complex.I) * t)).re = exp (α * t) * cos (β * t) ∧
      (Complex.exp ((α + β * Complex.I) * t)).im = exp (α * t) * sin (β * t) := by
  have he : (α + β * Complex.I) * t = ((α * t : ℝ) : ℂ) + ((β * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_re, Complex.exp_im]
  simp

/-- z = α + βi（α² + β² ≠ 0）のとき，e^{zt}/z の実部は e^{αt}(α cos βt + β sin βt)/(α² + β²)，
虚部は e^{αt}(α sin βt - β cos βt)/(α² + β²)。 -/
theorem cexp_div_re_im {α β : ℝ} (_h : α ^ 2 + β ^ 2 ≠ 0) (t : ℝ) :
    (Complex.exp ((α + β * Complex.I) * t) / (α + β * Complex.I)).re =
        exp (α * t) * (α * cos (β * t) + β * sin (β * t)) / (α ^ 2 + β ^ 2) ∧
      (Complex.exp ((α + β * Complex.I) * t) / (α + β * Complex.I)).im =
        exp (α * t) * (α * sin (β * t) - β * cos (β * t)) / (α ^ 2 + β ^ 2) := by
  obtain ⟨hre, him⟩ := cexp_re_im α β t
  have hn : Complex.normSq (α + β * Complex.I) = α ^ 2 + β ^ 2 := by
    rw [Complex.normSq_add_mul_I]
  rw [Complex.div_re, Complex.div_im, hn, hre, him]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  constructor <;> ring

/-- (2) 別解（複素数の指数関数）：z = α + βi とおくと (e^{zt}/z)' = e^{zt} で，その実部・虚部から
I = ∫ e^{αt} cos βt dt = e^{αt}(α cos βt + β sin βt)/(α² + β²) + C，
J = ∫ e^{αt} sin βt dt = e^{αt}(α sin βt - β cos βt)/(α² + β²) + C（C は積分定数）。 -/
theorem part2 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (I J : ℝ → ℝ) :
    ((∀ t, HasDerivAt I (exp (α * t) * cos (β * t)) t) ↔
      ∃ C, ∀ t, I t =
        exp (α * t) * (α * cos (β * t) + β * sin (β * t)) / (α ^ 2 + β ^ 2) + C) ∧
    ((∀ t, HasDerivAt J (exp (α * t) * sin (β * t)) t) ↔
      ∃ C, ∀ t, J t =
        exp (α * t) * (α * sin (β * t) - β * cos (β * t)) / (α ^ 2 + β ^ 2) + C) := by
  have h : α ^ 2 + β ^ 2 ≠ 0 := (add_pos (pow_pos hα 2) (pow_pos hβ 2)).ne'
  have hz : (α + β * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at this
    linarith
  -- e^{zt}/z の実部・虚部の導関数は e^{zt} の実部・虚部
  have hd (t : ℝ) := hasDerivAt_cexp_div hz t
  have hre (t : ℝ) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
  have him (t : ℝ) := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
  refine ⟨hasDerivAt_iff_eq_add_const fun t ↦ ?_, hasDerivAt_iff_eq_add_const fun t ↦ ?_⟩
  · convert hre t using 1
    · funext s
      exact (cexp_div_re_im h s).1.symm
    · exact (cexp_re_im α β t).1.symm
  · convert him t using 1
    · funext s
      exact (cexp_div_re_im h s).2.symm
    · exact (cexp_re_im α β t).2.symm

end Alt.Complex

namespace Alt.ByParts

/-- (e^{αt} cos βt)' = αe^{αt} cos βt - βe^{αt} sin βt。 -/
theorem hasDerivAt_exp_mul_cos (α β t : ℝ) :
    HasDerivAt (fun t ↦ exp (α * t) * cos (β * t))
      (α * (exp (α * t) * cos (β * t)) - β * (exp (α * t) * sin (β * t))) t := by
  have hl : HasDerivAt (fun t ↦ α * t) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hb : HasDerivAt (fun t ↦ β * t) β t := by simpa using (hasDerivAt_id t).const_mul β
  convert hl.exp.fun_mul hb.cos using 1
  ring

/-- (e^{αt} sin βt)' = αe^{αt} sin βt + βe^{αt} cos βt。 -/
theorem hasDerivAt_exp_mul_sin (α β t : ℝ) :
    HasDerivAt (fun t ↦ exp (α * t) * sin (β * t))
      (α * (exp (α * t) * sin (β * t)) + β * (exp (α * t) * cos (β * t))) t := by
  have hl : HasDerivAt (fun t ↦ α * t) α t := by simpa using (hasDerivAt_id t).const_mul α
  have hb : HasDerivAt (fun t ↦ β * t) β t := by simpa using (hasDerivAt_id t).const_mul β
  convert hl.exp.fun_mul hb.sin using 1
  ring

/-- 連続関数 f には原始関数 ∫_0^t f(s) ds がある。 -/
theorem exists_antideriv {f : ℝ → ℝ} (hf : Continuous f) : ∃ F : ℝ → ℝ, ∀ t, HasDerivAt F (f t) t :=
  ⟨fun t ↦ ∫ s in 0..t, f s, fun t ↦ (hf.integral_hasStrictDerivAt 0 t).hasDerivAt⟩

/-- I' = e^{αt} cos βt，J' = e^{αt} sin βt のとき，I を部分積分して αI - βJ = e^{αt} cos βt + C₁。 -/
theorem byParts_I {α β : ℝ} {I J : ℝ → ℝ} (hI : ∀ t, HasDerivAt I (exp (α * t) * cos (β * t)) t)
    (hJ : ∀ t, HasDerivAt J (exp (α * t) * sin (β * t)) t) :
    ∃ C₁, ∀ t, α * I t - β * J t = exp (α * t) * cos (β * t) + C₁ :=
  (hasDerivAt_iff_eq_add_const (hasDerivAt_exp_mul_cos α β)).1 fun t ↦
    ((hI t).const_mul α).fun_sub ((hJ t).const_mul β)

/-- I' = e^{αt} cos βt，J' = e^{αt} sin βt のとき，J を部分積分して βI + αJ = e^{αt} sin βt + C₂。 -/
theorem byParts_J {α β : ℝ} {I J : ℝ → ℝ} (hI : ∀ t, HasDerivAt I (exp (α * t) * cos (β * t)) t)
    (hJ : ∀ t, HasDerivAt J (exp (α * t) * sin (β * t)) t) :
    ∃ C₂, ∀ t, β * I t + α * J t = exp (α * t) * sin (β * t) + C₂ := by
  refine (hasDerivAt_iff_eq_add_const (hasDerivAt_exp_mul_sin α β)).1 fun t ↦ ?_
  convert ((hI t).const_mul β).fun_add ((hJ t).const_mul α) using 1
  ring

/-- 連立方程式 αI - βJ = e^{αt} cos βt + C₁，βI + αJ = e^{αt} sin βt + C₂ を解く（α² + β² ≠ 0）。 -/
theorem solve {α β : ℝ} (h : α ^ 2 + β ^ 2 ≠ 0) {I J : ℝ → ℝ}
    (hI : ∀ t, HasDerivAt I (exp (α * t) * cos (β * t)) t)
    (hJ : ∀ t, HasDerivAt J (exp (α * t) * sin (β * t)) t) :
    (∃ C, ∀ t, I t =
      exp (α * t) * (α * cos (β * t) + β * sin (β * t)) / (α ^ 2 + β ^ 2) + C) ∧
    (∃ C, ∀ t, J t =
      exp (α * t) * (α * sin (β * t) - β * cos (β * t)) / (α ^ 2 + β ^ 2) + C) := by
  obtain ⟨C₁, h₁⟩ := byParts_I hI hJ
  obtain ⟨C₂, h₂⟩ := byParts_J hI hJ
  refine ⟨⟨(α * C₁ + β * C₂) / (α ^ 2 + β ^ 2), fun t ↦ ?_⟩,
    ⟨(α * C₂ - β * C₁) / (α ^ 2 + β ^ 2), fun t ↦ ?_⟩⟩
  · -- α × (第1式) + β × (第2式) で J を消去
    rw [← add_div, eq_div_iff h]
    linear_combination α * h₁ t + β * h₂ t
  · -- α × (第2式) - β × (第1式) で I を消去
    rw [← add_div, eq_div_iff h]
    linear_combination α * h₂ t - β * h₁ t

/-- (2) 別解（部分積分）：部分積分で αI - βJ = e^{αt} cos βt，βI + αJ = e^{αt} sin βt を導き，
連立方程式を解いて
I = ∫ e^{αt} cos βt dt = e^{αt}(α cos βt + β sin βt)/(α² + β²) + C，
J = ∫ e^{αt} sin βt dt = e^{αt}(α sin βt - β cos βt)/(α² + β²) + C（C は積分定数）。 -/
theorem part2 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (I J : ℝ → ℝ) :
    ((∀ t, HasDerivAt I (exp (α * t) * cos (β * t)) t) ↔
      ∃ C, ∀ t, I t =
        exp (α * t) * (α * cos (β * t) + β * sin (β * t)) / (α ^ 2 + β ^ 2) + C) ∧
    ((∀ t, HasDerivAt J (exp (α * t) * sin (β * t)) t) ↔
      ∃ C, ∀ t, J t =
        exp (α * t) * (α * sin (β * t) - β * cos (β * t)) / (α ^ 2 + β ^ 2) + C) := by
  have h : α ^ 2 + β ^ 2 ≠ 0 := (add_pos (pow_pos hα 2) (pow_pos hβ 2)).ne'
  -- もう一方の不定積分を1つとっておく
  obtain ⟨J₀, hJ₀⟩ := exists_antideriv (f := fun t ↦ exp (α * t) * sin (β * t)) (by fun_prop)
  obtain ⟨I₀, hI₀⟩ := exists_antideriv (f := fun t ↦ exp (α * t) * cos (β * t)) (by fun_prop)
  refine ⟨⟨fun hI ↦ (solve h hI hJ₀).1, (hasDerivAt_iff_eq_add_const (hasDerivAt_I h)).2⟩,
    ⟨fun hJ ↦ (solve h hI₀ hJ).2, (hasDerivAt_iff_eq_add_const (hasDerivAt_J h)).2⟩⟩

end Alt.ByParts

end NyushiMath.Tohoku.Y2026.Science.Problem05
