module

public import Mathlib
import NyushiMath.Lib.Area

/-!
# 筑波大学 2026年度入試 文理共通 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tsukuba/Y2026/General/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Tsukuba.Y2026.General.Problem05

open MeasureTheory Set Real

/-- 連立不等式 t ≤ x ≤ e，0 ≤ xy ≤ log x によって定まる領域。 -/
def regionA (t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc t (exp 1) ∧ p.1 * p.2 ∈ Icc 0 (log p.1)}

/-- 連立不等式 x ≥ t/2，log t ≤ ty ≤ 1，log x ≤ xy ≤ 1 によって定まる領域。 -/
def regionB (t : ℝ) : Set (ℝ × ℝ) :=
  {p | t / 2 ≤ p.1 ∧ t * p.2 ∈ Icc (log t) 1 ∧ p.1 * p.2 ∈ Icc (log p.1) 1}

/-- 領域 regionA t の面積 A(t)。 -/
noncomputable def A (t : ℝ) : ℝ := (volume (regionA t)).toReal

/-- 領域 regionB t の面積 B(t)。 -/
noncomputable def B (t : ℝ) : ℝ := (volume (regionB t)).toReal

/-- x > 0 のとき，(log x / x)' = (1 - log x)/x²。 -/
theorem hasDerivAt_log_div_self {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ log x / x) ((1 - log x) / x ^ 2) x := by
  have h := (hasDerivAt_log hx.ne').div (hasDerivAt_id' x) hx.ne'
  rw [inv_mul_cancel₀ hx.ne', mul_one] at h
  exact h

/-- x > 0 のとき，(log x)²/2 の導関数は log x / x。 -/
theorem hasDerivAt_log_sq_div_two {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ log x ^ 2 / 2) (log x / x) x := by
  have h := ((hasDerivAt_log hx.ne').pow 2).div_const 2
  convert h using 1
  field_simp
  ring

/-- 1 < t < e のとき，t ≤ x ≤ e で 0 ≤ xy ≤ log x は 0 ≤ y ≤ log x / x と同値（x > 0 で割る）。 -/
theorem regionA_eq {t : ℝ} (ht₁ : 1 < t) :
    regionA t = {p | p.1 ∈ Icc t (exp 1) ∧ p.2 ∈ Icc (0 : ℝ) (log p.1 / p.1)} := by
  ext ⟨x, y⟩
  simp only [regionA, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hx, h0, hl⟩
    have hx0 : 0 < x := by linarith [hx.1]
    exact ⟨hx, (mul_nonneg_iff_of_pos_left hx0).1 h0, by rw [le_div_iff₀ hx0]; linarith⟩
  · rintro ⟨hx, h0, hl⟩
    have hx0 : 0 < x := by linarith [hx.1]
    exact ⟨hx, mul_nonneg hx0.le h0, by rw [le_div_iff₀ hx0] at hl; linarith⟩

/-- 1 < t のとき，∫_t^e (log x / x) dx = (1 - (log t)²)/2。 -/
theorem integral_log_div_self {t : ℝ} (ht₁ : 1 < t) :
    ∫ x in t..exp 1, log x / x = (1 - log t ^ 2) / 2 := by
  have hpos : ∀ x ∈ uIcc t (exp 1), 0 < x := fun x hx ↦ by
    have := (min_le_iff.1 hx.1)
    rcases this with h | h
    · linarith
    · linarith [exp_pos 1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_log_sq_div_two (hpos x hx))
    (ContinuousOn.intervalIntegrable (ContinuousOn.div (continuousOn_log.mono fun x hx ↦
      (hpos x hx).ne') continuousOn_id fun x hx ↦ (hpos x hx).ne'))]
  simp only [log_exp]
  ring

/-- (1) 1 < t < e のとき，A(t) = (1 - (log t)²)/2。 -/
theorem part1 {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < exp 1) : A t = (1 - log t ^ 2) / 2 := by
  have hpos : ∀ x ∈ Icc t (exp 1), 0 < x := fun x hx ↦ by linarith [hx.1]
  have hcont : ContinuousOn (fun x ↦ log x / x) (Icc t (exp 1)) :=
    ContinuousOn.div (continuousOn_log.mono fun x hx ↦ (hpos x hx).ne') continuousOn_id
      fun x hx ↦ (hpos x hx).ne'
  rw [A, regionA_eq ht₁, NyushiMath.area_between (g := fun x ↦ log x / x) measurable_const
    (measurable_log.div measurable_id) ht₂.le (integrableOn_const (by simp))
    (hcont.integrableOn_Icc) fun x hx ↦ div_nonneg (log_nonneg (by linarith [hx.1]))
      (hpos x hx).le]
  simp only [sub_zero]
  exact integral_log_div_self ht₁

/-- 1 < t < e のとき，B(t) の領域の面積は有限。 -/
theorem volume_regionB_ne_top {t : ℝ} (ht₁ : 1 < t) (_ht₂ : t < exp 1) :
    volume (regionB t) ≠ ⊤ := by
  have ht0 : 0 < t := by linarith
  -- 領域は長方形 [t/2, e] × [log t / t, 1/t] に含まれる
  refine ne_top_of_le_ne_top (measure_Icc_lt_top (a := (t / 2, log t / t))
    (b := (exp 1, 1 / t))).ne (measure_mono ?_)
  rintro ⟨x, y⟩ ⟨hx, ⟨hty₁, hty₂⟩, ⟨hxy₁, hxy₂⟩⟩
  have hx0 : 0 < x := by linarith
  refine ⟨⟨hx, ?_⟩, ?_, ?_⟩
  · change log t / t ≤ y
    rw [div_le_iff₀ ht0]; linarith
  · change x ≤ exp 1
    exact (log_le_iff_le_exp hx0).1 (show log x ≤ 1 by linarith)
  · change y ≤ 1 / t
    rw [le_div_iff₀ ht0]; linarith

/-- g(x) = log x / x は 0 < x ≦ e で増加する（g'(x) = (1 - log x)/x² ≧ 0）。 -/
theorem monotoneOn_log_div_self : MonotoneOn (fun x ↦ log x / x) (Ioc 0 (exp 1)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (exp 1)) ?_ ?_ ?_
  · exact ContinuousOn.div (continuousOn_log.mono fun x hx ↦ hx.1.ne') continuousOn_id
      fun x hx ↦ hx.1.ne'
  · rw [interior_Ioc]
    exact fun x hx ↦ (hasDerivAt_log_div_self hx.1).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro x hx
    rw [(hasDerivAt_log_div_self hx.1).deriv]
    have : log x < 1 := by rw [log_lt_iff_lt_exp hx.1]; exact hx.2
    exact div_nonneg (by linarith) (by positivity)

/-- 1 < t < e のとき，B(t) の領域は t/2 ≦ x ≦ e，max(log t / t, log x / x) ≦ y ≦ min(1/t, 1/x)
（t > 0，x > 0 で割る。log x ≦ xy ≦ 1 から log x ≦ 1，つまり x ≦ e）。 -/
theorem regionB_eq {t : ℝ} (ht₁ : 1 < t) :
    regionB t = {p | p.1 ∈ Icc (t / 2) (exp 1) ∧
      p.2 ∈ Icc (max (log t / t) (log p.1 / p.1)) (min (1 / t) (1 / p.1))} := by
  have ht0 : 0 < t := by linarith
  ext ⟨x, y⟩
  simp only [regionB, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hx, ⟨hty₁, hty₂⟩, ⟨hxy₁, hxy₂⟩⟩
    have hx0 : 0 < x := by linarith
    refine ⟨⟨hx, (log_le_iff_le_exp hx0).1 (by linarith)⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [div_le_iff₀ ht0]; linarith
    · rw [div_le_iff₀ hx0]; linarith
    · rw [le_div_iff₀ ht0]; linarith
    · rw [le_div_iff₀ hx0]; linarith
  · rintro ⟨⟨hx, -⟩, ⟨hty₁, hxy₁⟩, hty₂, hxy₂⟩
    have hx0 : 0 < x := by linarith
    rw [div_le_iff₀ ht0] at hty₁
    rw [div_le_iff₀ hx0] at hxy₁
    rw [le_div_iff₀ ht0] at hty₂
    rw [le_div_iff₀ hx0] at hxy₂
    exact ⟨hx, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- (i) t/2 ≦ x ≦ t のとき，max(log t / t, log x / x) = log t / t，min(1/t, 1/x) = 1/t。 -/
theorem bounds_of_le {t x : ℝ} (ht₁ : 1 < t) (ht₂ : t < exp 1) (hx : x ∈ Icc (t / 2) t) :
    max (log t / t) (log x / x) = log t / t ∧ min (1 / t) (1 / x) = 1 / t := by
  have hx0 : 0 < x := by linarith [hx.1]
  refine ⟨max_eq_left ?_, min_eq_left ?_⟩
  · exact monotoneOn_log_div_self ⟨hx0, by linarith [hx.2]⟩ ⟨by linarith, ht₂.le⟩ hx.2
  · exact one_div_le_one_div_of_le hx0 hx.2

/-- (ii) t ≦ x ≦ e のとき，max(log t / t, log x / x) = log x / x，min(1/t, 1/x) = 1/x。 -/
theorem bounds_of_ge {t x : ℝ} (ht₁ : 1 < t) (hx : x ∈ Icc t (exp 1)) :
    max (log t / t) (log x / x) = log x / x ∧ min (1 / t) (1 / x) = 1 / x := by
  have ht0 : 0 < t := by linarith
  refine ⟨max_eq_right ?_, min_eq_right ?_⟩
  · exact monotoneOn_log_div_self ⟨ht0, by linarith [hx.2, hx.1]⟩ ⟨by linarith [hx.1], hx.2⟩
      hx.1
  · exact one_div_le_one_div_of_le ht0 hx.1

/-- 1 < t のとき，∫_t^e (1/x - log x / x) dx = 1/2 - log t + (log t)²/2。 -/
theorem integral_one_div_sub_log_div_self {t : ℝ} (ht₁ : 1 < t) :
    ∫ x in t..exp 1, (1 / x - log x / x) = 1 / 2 - log t + log t ^ 2 / 2 := by
  have hpos : ∀ x ∈ uIcc t (exp 1), 0 < x := fun x hx ↦ by
    rcases min_le_iff.1 hx.1 with h | h
    · linarith
    · linarith [exp_pos 1]
  have hderiv : ∀ x ∈ uIcc t (exp 1),
      HasDerivAt (fun x ↦ log x - log x ^ 2 / 2) (1 / x - log x / x) x := fun x hx ↦ by
    rw [one_div]
    exact (hasDerivAt_log (hpos x hx).ne').sub (hasDerivAt_log_sq_div_two (hpos x hx))
  have hcont : ContinuousOn (fun x ↦ 1 / x - log x / x) (uIcc t (exp 1)) :=
    ContinuousOn.sub (continuousOn_const.div continuousOn_id fun x hx ↦ (hpos x hx).ne')
      (ContinuousOn.div (continuousOn_log.mono fun x hx ↦ (hpos x hx).ne') continuousOn_id
        fun x hx ↦ (hpos x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [log_exp]
  ring

/-- 1 < t < e のとき，B(t) = ((log t)² - 3 log t + 2)/2。 -/
theorem B_eq {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < exp 1) :
    B t = (log t ^ 2 - 3 * log t + 2) / 2 := by
  have ht0 : 0 < t := by linarith
  have hpos : ∀ x ∈ Icc (t / 2) (exp 1), 0 < x := fun x hx ↦ by linarith [hx.1]
  set f : ℝ → ℝ := fun x ↦ max (log t / t) (log x / x) with hf
  set g : ℝ → ℝ := fun x ↦ min (1 / t) (1 / x) with hg
  have hfc : ContinuousOn f (Icc (t / 2) (exp 1)) :=
    ContinuousOn.sup continuousOn_const
      (ContinuousOn.div (continuousOn_log.mono fun x hx ↦ (hpos x hx).ne')
        continuousOn_id fun x hx ↦ (hpos x hx).ne')
  have hgc : ContinuousOn g (Icc (t / 2) (exp 1)) :=
    ContinuousOn.inf continuousOn_const
      (continuousOn_const.div continuousOn_id fun x hx ↦ (hpos x hx).ne')
  have hfg : ∀ x ∈ Icc (t / 2) (exp 1), f x ≤ g x := fun x hx ↦ by
    rcases le_total x t with h | h
    · rw [hf, hg]
      simp only
      rw [(bounds_of_le ht₁ ht₂ ⟨hx.1, h⟩).1, (bounds_of_le ht₁ ht₂ ⟨hx.1, h⟩).2,
        div_le_div_iff_of_pos_right ht0]
      exact (log_le_iff_le_exp ht0).2 ht₂.le
    · rw [hf, hg]
      simp only
      rw [(bounds_of_ge ht₁ ⟨h, hx.2⟩).1, (bounds_of_ge ht₁ ⟨h, hx.2⟩).2,
        div_le_div_iff_of_pos_right (hpos x hx)]
      exact (log_le_iff_le_exp (hpos x hx)).2 (by simpa using hx.2)
  have hle : t / 2 ≤ exp 1 := by linarith
  rw [B, regionB_eq ht₁, NyushiMath.area_between (f := f) (g := g)
    (measurable_const.max (measurable_log.div measurable_id))
    (measurable_const.min (measurable_const.div measurable_id)) hle hfc.integrableOn_Icc
    hgc.integrableOn_Icc hfg]
  have hint : IntervalIntegrable (fun x ↦ g x - f x) volume (t / 2) (exp 1) :=
    ((hgc.sub hfc).mono (by rw [uIcc_of_le hle])).intervalIntegrable
  -- 区間 [t/2, t] と [t, e] に分ける
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
    (hint.mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl ht₂.le))
    (hint.mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le ht₂.le]; exact Icc_subset_Icc (by linarith) le_rfl))]
  -- (i) t/2 ≦ x ≦ t では幅 1/t - log t / t の長方形
  have h₁ : ∫ x in t / 2..t, (g x - f x) = ∫ _ in t / 2..t, (1 / t - log t / t) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hb := bounds_of_le ht₁ ht₂ hx
    simp only [hf, hg, hb.1, hb.2]
  -- (ii) t ≦ x ≦ e では 1/x - log x / x
  have h₂ : ∫ x in t..exp 1, (g x - f x) = ∫ x in t..exp 1, (1 / x - log x / x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ht₂.le] at hx
    have hb := bounds_of_ge ht₁ hx
    simp only [hf, hg, hb.1, hb.2]
  rw [h₁, h₂, intervalIntegral.integral_const, integral_one_div_sub_log_div_self ht₁,
    smul_eq_mul]
  field_simp
  ring

/-- 1 < t < e のとき，B(t)/A(t) = (2 - log t)/(1 + log t)。 -/
theorem B_div_A {t : ℝ} (ht₁ : 1 < t) (ht₂ : t < exp 1) :
    B t / A t = (2 - log t) / (1 + log t) := by
  have hl₀ : 0 < log t := log_pos ht₁
  have hl₁ : log t < 1 := by rw [log_lt_iff_lt_exp (by linarith)]; exact ht₂
  rw [B_eq ht₁ ht₂, part1 ht₁ ht₂, div_eq_div_iff (by nlinarith) (by linarith)]
  ring

/-- u = log t とおいた B(t)/A(t) = (2 - u)/(1 + u) = 3/(1 + u) - 1 は 0 ≦ u ≦ 1 で単調減少。 -/
theorem strictAntiOn_ratio : StrictAntiOn (fun u : ℝ ↦ (2 - u) / (1 + u)) (Icc 0 1) := by
  intro u hu v hv huv
  have hu₀ : 0 < 1 + u := by linarith [hu.1]
  have hv₀ : 0 < 1 + v := by linarith [hv.1]
  simp only
  rw [div_lt_div_iff₀ hv₀ hu₀]
  nlinarith

/-- (2 - u)/(1 + u) は 0 ≦ u ≦ 1 で連続。 -/
theorem continuousOn_ratio : ContinuousOn (fun u : ℝ ↦ (2 - u) / (1 + u)) (Icc 0 1) :=
  (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
    fun u hu ↦ by linarith [hu.1]

/-- (2) t が 1 < t < e の範囲を動くとき，B(t)/A(t) のとりうる値の範囲は 1/2 < B(t)/A(t) < 2。 -/
theorem part2 (s : ℝ) :
    (∃ t, 1 < t ∧ t < exp 1 ∧ B t / A t = s) ↔ s ∈ Ioo (1 / 2) 2 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · -- u = log t とおくと 0 < u < 1 で，単調減少だから (2 - 1)/(1 + 1) < (2 - u)/(1 + u) < (2 - 0)/(1 + 0)
    rintro ⟨t, ht₁, ht₂, rfl⟩
    have hl₀ : 0 < log t := log_pos ht₁
    have hl₁ : log t < 1 := by rw [log_lt_iff_lt_exp (by linarith)]; exact ht₂
    have hu : log t ∈ Icc (0 : ℝ) 1 := ⟨hl₀.le, hl₁.le⟩
    rw [B_div_A ht₁ ht₂]
    have hlt₁ := strictAntiOn_ratio hu h1 hl₁
    have hlt₀ := strictAntiOn_ratio h0 hu hl₀
    norm_num at hlt₁ hlt₀
    exact ⟨hlt₁, hlt₀⟩
  · -- 連続で u → +0 のとき 2，u → 1 - 0 のとき 1/2 に近づくので，その間の値はすべてとる
    intro hs
    obtain ⟨u, ⟨hu₀, hu₁⟩, hus⟩ :=
      intermediate_value_Ioo' zero_le_one continuousOn_ratio (by norm_num at hs ⊢; exact hs)
    have ht₁ : 1 < exp u := by simpa using exp_lt_exp.2 hu₀
    have ht₂ : exp u < exp 1 := exp_lt_exp.2 hu₁
    exact ⟨exp u, ht₁, ht₂, by rw [B_div_A ht₁ ht₂, log_exp]; exact hus⟩

namespace Alt.SolveEquation

/-- (2) 別解（方程式を解く）：t が 1 < t < e の範囲を動くとき，B(t)/A(t) のとりうる値の範囲は 1/2 < B(t)/A(t) < 2。 -/
theorem part2 (s : ℝ) :
    (∃ t, 1 < t ∧ t < exp 1 ∧ B t / A t = s) ↔ s ∈ Ioo (1 / 2) 2 := by
  constructor
  · -- T = log t とおくと 0 < T < 1 で，(2 - T)/(1 + T) = 3/(1 + T) - 1 は減少
    rintro ⟨t, ht₁, ht₂, rfl⟩
    have hl₀ : 0 < log t := log_pos ht₁
    have hl₁ : log t < 1 := by rw [log_lt_iff_lt_exp (by linarith)]; exact ht₂
    rw [B_div_A ht₁ ht₂]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  · -- (2 - T)/(1 + T) = s を解くと T = (2 - s)/(1 + s) ∈ (0, 1)
    rintro ⟨hs₁, hs₂⟩
    have hs : 0 < 1 + s := by linarith
    set T := (2 - s) / (1 + s) with hT
    have hT₀ : 0 < T := div_pos (by linarith) hs
    have hT₁ : T < 1 := by rw [hT, div_lt_one hs]; linarith
    refine ⟨exp T, by simpa using exp_lt_exp.2 hT₀, exp_lt_exp.2 hT₁, ?_⟩
    rw [B_div_A (by simpa using exp_lt_exp.2 hT₀) (exp_lt_exp.2 hT₁), log_exp,
      div_eq_iff (by linarith), hT]
    field_simp
    ring

end Alt.SolveEquation

end NyushiMath.Tsukuba.Y2026.General.Problem05
