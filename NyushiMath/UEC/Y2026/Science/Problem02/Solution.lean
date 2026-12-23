module

public import Mathlib
import NyushiMath.Lib.Antiderivative
import NyushiMath.Lib.Area
import NyushiMath.Lib.IncreaseDecrease
import NyushiMath.Lib.LocalExtremum
import NyushiMath.Lib.RegionBetween

/-!
# 電気通信大学 2026年度入試 理系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/UEC/Y2026/Science/Problem02/README.md)

(3) の被積分関数は t = 0，-1 で定義されないので，不定積分は定義域を分ける3つの区間
t < -1，-1 < t < 0，t > 0 のそれぞれで考える（積分定数は区間ごとにとる）。
-/

@[expose] public section

namespace NyushiMath.UEC.Y2026.Science.Problem02

open MeasureTheory Set Real Filter Topology

/-- f(x) = (3eˣ - 1)/(eˣ + 1)²。 -/
noncomputable def f (x : ℝ) : ℝ := (3 * exp x - 1) / (exp x + 1) ^ 2

/-- 商の微分より f'(x) = eˣ(5 - 3eˣ)/(eˣ + 1)³。 -/
theorem hasDerivAt_f (x : ℝ) :
    HasDerivAt f (exp x * (5 - 3 * exp x) / (exp x + 1) ^ 3) x := by
  have h0 : exp x + 1 ≠ 0 := by positivity
  convert (((hasDerivAt_exp x).const_mul 3).sub_const 1).fun_div
    (((hasDerivAt_exp x).add_const 1).fun_pow 2) (pow_ne_zero 2 h0) using 1
  · rfl
  · push_cast
    field_simp
    ring

/-- f は連続。 -/
theorem continuous_f : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_f x).continuousAt

/-- 増減表：x ≤ log(5/3) で f は増加（x < log(5/3) で 3eˣ < 5 だから f'(x) > 0）。 -/
theorem strictMonoOn_f : StrictMonoOn f (Iic (log (5 / 3))) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) continuous_f.continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  have h : exp x < 5 / 3 := (lt_log_iff_exp_lt (by norm_num)).1 hx
  rw [(hasDerivAt_f x).deriv]
  have : 0 < 5 - 3 * exp x := by linarith
  positivity

/-- 増減表：x ≥ log(5/3) で f は減少（x > log(5/3) で 3eˣ > 5 だから f'(x) < 0）。 -/
theorem strictAntiOn_f : StrictAntiOn f (Ici (log (5 / 3))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) continuous_f.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have h : 5 / 3 < exp x := (log_lt_iff_lt_exp (by norm_num)).1 hx
  rw [(hasDerivAt_f x).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos x) (by linarith)) (by positivity)

/-- f(log(5/3)) = 9/16。 -/
theorem f_log : f (log (5 / 3)) = 9 / 16 := by
  rw [f, exp_log (by norm_num)]
  norm_num

/-- 増減表より，f は x = log(5/3) で最大値 9/16 をとる。 -/
theorem f_le (x : ℝ) : f x ≤ 9 / 16 := by
  rw [← f_log]
  rcases le_total x (log (5 / 3)) with h | h
  · exact strictMonoOn_f.monotoneOn h self_mem_Iic h
  · exact strictAntiOn_f.antitoneOn self_mem_Ici h h

/-- (1) f(x) の極大値は 9/16 で，極小値はない。 -/
theorem part1 :
    f '' {x | IsLocalMax f x} = {9 / 16} ∧ f '' {x | IsLocalMin f x} = ∅ := by
  constructor
  · ext y
    constructor
    · -- 極大となる点では f'(x) = 0 だから，x = log(5/3)
      rintro ⟨x, hx, rfl⟩
      have hd := hx.hasDerivAt_eq_zero (hasDerivAt_f x)
      have h0 : exp x + 1 ≠ 0 := by positivity
      have h5 : 5 - 3 * exp x = 0 :=
        (mul_eq_zero.1 ((div_eq_zero_iff.1 hd).resolve_right (pow_ne_zero 3 h0))).resolve_left
          (exp_pos x).ne'
      have : x = log (5 / 3) := by rw [← log_exp x]; congr 1; linarith
      rw [this, f_log, mem_singleton_iff]
    · rintro rfl
      refine ⟨log (5 / 3), Eventually.of_forall fun x ↦ ?_, f_log⟩
      rw [f_log]
      exact f_le x
  · -- 増減表より，どの点の左側または右側でも f の値はより小さい
    refine image_eq_empty.2 (eq_empty_of_forall_notMem fun x hx ↦ ?_)
    rcases le_total x (log (5 / 3)) with h | h
    · exact NyushiMath.not_isLocalMin_of_strictMonoOn (a := x - 1) ⟨by linarith, le_rfl⟩
        (strictMonoOn_f.mono fun y hy ↦ hy.2.trans h) hx
    · exact NyushiMath.not_isLocalMin_of_strictAntiOn (b := x + 1) ⟨le_rfl, by linarith⟩
        (strictAntiOn_f.mono fun y hy ↦ h.trans hy.1) hx

/-- x → -∞ のとき eˣ → 0 より f(x) → -1。 -/
theorem tendsto_f_atBot : Tendsto f atBot (𝓝 (-1)) := by
  have h := ((tendsto_exp_atBot.const_mul 3).sub_const 1).div
    ((tendsto_exp_atBot.add_const 1).pow 2) (by norm_num)
  convert h using 1
  · rfl
  · norm_num

/-- f(x) > -1（f(x) + 1 = eˣ(eˣ + 5)/(eˣ + 1)² > 0）。 -/
theorem neg_one_lt_f (x : ℝ) : -1 < f x := by
  have h : f x + 1 = exp x * (exp x + 5) / (exp x + 1) ^ 2 := by
    have h0 : exp x + 1 ≠ 0 := by positivity
    rw [f]
    field_simp
    ring
  have : 0 < f x + 1 := by rw [h]; positivity
  linarith

/-- (2) y = f(x) の値域は -1 < y ≤ 9/16。 -/
theorem part2 : range f = Ioc (-1) (9 / 16) := by
  refine Subset.antisymm (range_subset_iff.2 fun x ↦ ⟨neg_one_lt_f x, f_le x⟩) fun y hy ↦ ?_
  -- x → -∞ で f(x) → -1 < y，f(log(5/3)) = 9/16 ≥ y だから，中間値の定理より y の値をとる
  obtain ⟨u, hu⟩ := (tendsto_f_atBot.eventually (gt_mem_nhds hy.1)).exists
  exact mem_range_of_exists_le_of_exists_ge continuous_f ⟨u, hu.le⟩ ⟨_, hy.2.trans_eq f_log.symm⟩

/-- (3) の不定積分を考える区間：t < -1，-1 < t < 0，t > 0。 -/
def domains : Set (Set ℝ) := {Iio (-1), Ioo (-1) 0, Ioi 0}

/-- 各区間は連結な開集合で，t ≠ 0，t + 1 ≠ 0 を満たす。 -/
theorem domains_spec {s : Set ℝ} (hs : s ∈ domains) :
    IsOpen s ∧ IsPreconnected s ∧ ∀ t ∈ s, t ≠ 0 ∧ t + 1 ≠ 0 := by
  rcases hs with rfl | rfl | rfl
  · refine ⟨isOpen_Iio, isPreconnected_Iio, fun t (ht : t < -1) ↦ ⟨?_, ?_⟩⟩ <;> linarith
  · exact ⟨isOpen_Ioo, isPreconnected_Ioo, fun t ht ↦ ⟨ht.2.ne, by linarith [ht.1]⟩⟩
  · refine ⟨isOpen_Ioi, isPreconnected_Ioi, fun t (ht : 0 < t) ↦ ⟨ht.ne', by linarith⟩⟩

/-- 1/(t(t + 1)) = 1/t - 1/(t + 1) より，1/(t(t + 1)) の原始関数は
log |t| - log |t + 1| = log |t/(t + 1)|。 -/
theorem hasDerivAt_I {t : ℝ} (h0 : t ≠ 0) (h1 : t + 1 ≠ 0) :
    HasDerivAt (fun t ↦ log |t / (t + 1)|) (1 / (t * (t + 1))) t := by
  have h := (hasDerivAt_log h0).sub (((hasDerivAt_id' t).add_const 1).log h1)
  have hd : t⁻¹ - 1 / (t + 1) = 1 / (t * (t + 1)) := by
    field_simp
    ring
  rw [hd] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h0,
    (continuous_add_const (1 : ℝ)).continuousAt.eventually_ne h1] with x hx hx1
  rw [log_abs, log_div hx hx1]
  rfl

/-- 1/(t + 1) の導関数は -1/(t + 1)²。 -/
theorem hasDerivAt_one_div {t : ℝ} (h1 : t + 1 ≠ 0) :
    HasDerivAt (fun t ↦ 1 / (t + 1)) (-1 / (t + 1) ^ 2) t := by
  simpa only [one_div] using ((hasDerivAt_id' t).add_const 1).fun_inv h1

/-- 1/(t(t + 1)²) = 1/(t(t + 1)) - 1/(t + 1)² より，1/(t(t + 1)²) の原始関数は
log |t/(t + 1)| + 1/(t + 1)。 -/
theorem hasDerivAt_J {t : ℝ} (h0 : t ≠ 0) (h1 : t + 1 ≠ 0) :
    HasDerivAt (fun t ↦ log |t / (t + 1)| + 1 / (t + 1)) (1 / (t * (t + 1) ^ 2)) t := by
  convert (hasDerivAt_I h0 h1).fun_add (hasDerivAt_one_div h1) using 1
  field_simp
  ring

/-- (3) I = ∫ 1/(t(t + 1)) dt = log |t/(t + 1)| + C，
J = ∫ 1/(t(t + 1)²) dt = log |t/(t + 1)| + 1/(t + 1) + C（C は積分定数）：定義域の各区間 s で
F' = 1/(t(t + 1)) となる F は log |t/(t + 1)| + C の形の関数に限り，J も同様。 -/
theorem part3 (s : Set ℝ) (hs : s ∈ domains) (I J : ℝ → ℝ) :
    ((∀ t ∈ s, HasDerivAt I (1 / (t * (t + 1))) t) ↔
      ∃ C, ∀ t ∈ s, I t = log |t / (t + 1)| + C) ∧
    ((∀ t ∈ s, HasDerivAt J (1 / (t * (t + 1) ^ 2)) t) ↔
      ∃ C, ∀ t ∈ s, J t = log |t / (t + 1)| + 1 / (t + 1) + C) := by
  obtain ⟨ho, hc, hne⟩ := domains_spec hs
  exact ⟨NyushiMath.hasDerivAt_iff_exists_eq_add ho hc fun t ht ↦
      hasDerivAt_I (hne t ht).1 (hne t ht).2,
    NyushiMath.hasDerivAt_iff_exists_eq_add ho hc fun t ht ↦
      hasDerivAt_J (hne t ht).1 (hne t ht).2⟩

/-- 曲線 y = f(x)（x ≤ M の部分）。 -/
def curve (M : ℝ) : Set (ℝ × ℝ) := {p | p.1 ≤ M ∧ p.2 = f p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 直線 x = M。 -/
def lineM (M : ℝ) : Set (ℝ × ℝ) := {p | p.1 = M}

/-- x ≤ M の範囲で曲線 y = f(x) と x 軸および直線 x = M で囲まれた領域：曲線（x ≤ M の部分），
x 軸，直線 x = M のいずれの上にもない点のうち，これらを横切らずに行ける範囲（3つの和集合の補集合の
連結成分）が有界であるもの全体の閉包（囲まれた部分は境界を含む）。 -/
def region (M : ℝ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve M ∪ xAxis ∪ lineM M ∧
    Bornology.IsBounded (connectedComponentIn (curve M ∪ xAxis ∪ lineM M)ᶜ p)}

/-- 領域の面積 S(M)。 -/
noncomputable def S (M : ℝ) : ℝ := (volume (region M)).toReal

/-- f(x) > 0 ⇔ 3eˣ > 1 ⇔ x > -log 3。 -/
theorem f_pos_iff (x : ℝ) : 0 < f x ↔ -log 3 < x := by
  rw [f, div_pos_iff_of_pos_right (by positivity), ← log_inv, log_lt_iff_lt_exp (by norm_num)]
  constructor <;> intro h <;> linarith

/-- f(-log 3) = 0（曲線と x 軸の交点）。 -/
theorem f_neg_log : f (-log 3) = 0 := by
  rw [f, exp_neg, exp_log (by norm_num)]
  norm_num

/-- x ≥ -log 3 で f(x) ≥ 0。 -/
theorem f_nonneg {x : ℝ} (hx : -log 3 ≤ x) : 0 ≤ f x := by
  rcases hx.eq_or_lt with rfl | h
  · exact f_neg_log.ge
  · exact ((f_pos_iff x).2 h).le

/-- x < M の部分で，-log 3 < x，0 < y < f(x) の外にある境界上にない点を含む連結成分は
有界でない：曲線と x 軸の両方より上または下の点からは上または下へ，x < -log 3 で曲線と x 軸の間に
ある点からは（f が増加するので）左へ，いくらでも遠くへ行ける。 -/
theorem not_isBounded_of_lt {M : ℝ} {p : ℝ × ℝ} (hp : p ∉ curve M ∪ xAxis ∪ lineM M)
    (hpM : p.1 < M) (hR : ¬(-log 3 < p.1 ∧ 0 < p.2 ∧ p.2 < f p.1)) :
    ¬ Bornology.IsBounded (connectedComponentIn (curve M ∪ xAxis ∪ lineM M)ᶜ p) := by
  have hf : p.2 ≠ f p.1 := fun h ↦ hp (Or.inl (Or.inl ⟨hpM.le, h⟩))
  have h0 : p.2 ≠ 0 := fun h ↦ hp (Or.inl (Or.inr h))
  -- p と同じ縦線上にある境界の点は，曲線上の点と x 軸上の点だけ
  have hS : ∀ q ∈ curve M ∪ xAxis ∪ lineM M, q.1 = p.1 → q.2 = f p.1 ∨ q.2 = 0 := by
    rintro q ((hq | hq) | hq) h
    · exact Or.inl (h ▸ hq.2)
    · exact Or.inr hq
    · exact absurd (h.symm.trans hq) hpM.ne
  rcases h0.lt_or_gt with hy | hy
  · rcases hf.lt_or_gt with hyf | hyf
    · refine NyushiMath.not_isBounded_connectedComponentIn_of_below fun q hq h ↦ ?_
      rcases hS q hq h with h | h <;> rwa [h]
    · have hx : p.1 ≤ -log 3 := by
        by_contra! h
        linarith [(f_pos_iff _).2 h]
      have hlog : -log 3 ≤ log (5 / 3) := by
        linarith [log_pos (by norm_num : (1 : ℝ) < 3), log_pos (by norm_num : (1 : ℝ) < 5 / 3)]
      refine NyushiMath.not_isBounded_connectedComponentIn_of_left ?_
      rintro q ((hq | hq) | hq) h
      · by_contra! hle
        have := strictMonoOn_f.monotoneOn (hle.trans (hx.trans hlog)) (hx.trans hlog) hle
        rw [← hq.2, h] at this
        exact absurd hyf this.not_gt
      · exact absurd (h.symm.trans hq) h0
      · exact hpM.trans_eq (Eq.symm hq)
  · have hyf : f p.1 < p.2 := by
      refine hf.lt_or_gt.resolve_left fun h ↦ hR ⟨(f_pos_iff _).1 (hy.trans h), hy, h⟩
    refine NyushiMath.not_isBounded_connectedComponentIn_of_above fun q hq h ↦ ?_
    rcases hS q hq h with h | h <;> rwa [h]

/-- M > -log 3 のとき，囲まれた領域は -log 3 ≤ x ≤ M，0 ≤ y ≤ f(x) の部分。 -/
theorem region_eq {M : ℝ} (hM : -log 3 < M) :
    region M = {p | p.1 ∈ Icc (-log 3) M ∧ p.2 ∈ Icc 0 (f p.1)} := by
  refine NyushiMath.closure_enclosed_eq_between (u := fun _ ↦ 0) continuous_const continuous_f hM
    (fun x hx ↦ (f_pos_iff x).2 hx.1) ?_ ?_ ?_
  · rintro p ⟨hx, hy⟩ ((h | h) | h)
    · exact hy.2.ne h.2
    · exact hy.1.ne' h
    · exact hx.2.ne h
  · intro p hx hy hp
    have hf : p.2 ≠ f p.1 := fun h ↦ hp (Or.inl (Or.inl ⟨hx.2, h⟩))
    have h0 : p.2 ≠ 0 := fun h ↦ hp (Or.inl (Or.inr h))
    have hpM : p.1 ≠ M := fun h ↦ hp (Or.inr h)
    have hy0 : 0 < p.2 := lt_of_le_of_ne hy.1 h0.symm
    have hyf : p.2 < f p.1 := lt_of_le_of_ne hy.2 hf
    exact ⟨⟨(f_pos_iff _).1 (hy0.trans hyf), lt_of_le_of_ne hx.2 hpM⟩, hy0, hyf⟩
  · intro p hp hR
    have hpM : p.1 ≠ M := fun h ↦ hp (Or.inr h)
    rcases hpM.lt_or_gt with h | h
    · exact not_isBounded_of_lt hp h fun ⟨h₁, h₂, h₃⟩ ↦ hR ⟨⟨h₁, h⟩, h₂, h₃⟩
    · -- x > M の点からは右へ遠くへ行ける
      refine NyushiMath.not_isBounded_connectedComponentIn_of_right ?_
      rintro q ((hq | hq) | hq) hqp
      · exact hq.1.trans_lt h
      · exact absurd (hqp.symm.trans hq) fun h ↦ hp (Or.inl (Or.inr h))
      · exact lt_of_eq_of_lt hq h

/-- 領域の面積は S(M) = ∫_{-log 3}^M f(x) dx。 -/
theorem S_eq_integral {M : ℝ} (hM : -log 3 < M) : S M = ∫ x in (-log 3)..M, f x := by
  rw [S, region_eq hM, NyushiMath.area_between measurable_const continuous_f.measurable hM.le
    (integrableOn_const (by simp)) continuous_f.integrableOn_Icc fun x hx ↦ f_nonneg hx.1]
  simp

/-- t = eˣ とおくと ∫_{-log 3}^M f(x) dx = ∫_{1/3}^{e^M} {3/(t + 1)² - 1/(t(t + 1)²)} dt。 -/
theorem integral_f_eq (M : ℝ) : ∫ x in (-log 3)..M, f x =
    ∫ t in (1 / 3)..exp M, (3 / (t + 1) ^ 2 - 1 / (t * (t + 1) ^ 2)) := by
  have h3 : exp (-log 3) = 1 / 3 := by rw [exp_neg, exp_log (by norm_num), one_div]
  rw [← h3, ← intervalIntegral.integral_comp_mul_deriv'' continuous_exp.continuousOn
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) continuous_exp.continuousOn]
  · refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have h0 : exp x + 1 ≠ 0 := by positivity
    simp only [f, Function.comp_apply]
    field_simp
  · rintro _ ⟨x, _, rfl⟩
    have h0 : exp x + 1 ≠ 0 := by positivity
    have h1 := (exp_pos x).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp [h0, h1]))

/-- (3) の J を用いると，b > 0 のとき ∫_{1/3}^b {3/(t + 1)² - 1/(t(t + 1)²)} dt
= [-4/(t + 1) - log |t/(t + 1)|]_{1/3}^b = 3 - log 4 - 4/(b + 1) - log(b/(b + 1))。 -/
theorem integral_t {b : ℝ} (hb : 0 < b) :
    ∫ t in (1 / 3)..b, (3 / (t + 1) ^ 2 - 1 / (t * (t + 1) ^ 2)) =
      3 - log 4 - 4 / (b + 1) - log (b / (b + 1)) := by
  have hpos : ∀ t ∈ uIcc (1 / 3) b, 0 < t := fun t ht ↦
    lt_of_lt_of_le (lt_min (by norm_num) hb) ht.1
  have hd : ∀ t ∈ uIcc (1 / 3) b, HasDerivAt
      (fun t ↦ -3 * (1 / (t + 1)) - (log |t / (t + 1)| + 1 / (t + 1)))
      (3 / (t + 1) ^ 2 - 1 / (t * (t + 1) ^ 2)) t := fun t ht ↦ by
    have h0 := hpos t ht
    have h1 : t + 1 ≠ 0 := by positivity
    convert ((hasDerivAt_one_div h1).const_mul (-3)).fun_sub (hasDerivAt_J h0.ne' h1) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable ?_)]
  · have h4 : log (1 / 3 / (1 / 3 + 1)) = -log 4 := by
      rw [← log_inv]
      norm_num
    rw [log_abs, log_abs, h4]
    ring
  · intro t ht
    have h0 := hpos t ht
    have h1 : t + 1 ≠ 0 := by positivity
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp [h0.ne', h1]))

/-- M ≥ 0 のとき S(M) = 3 - log 4 - 4/(e^M + 1) - log(e^M/(e^M + 1))。 -/
theorem S_eq {M : ℝ} (hM : 0 ≤ M) :
    S M = 3 - log 4 - 4 / (exp M + 1) - log (exp M / (exp M + 1)) := by
  have h3 : -log 3 < M := by linarith [log_pos (by norm_num : (1 : ℝ) < 3)]
  rw [S_eq_integral h3, integral_f_eq, integral_t (exp_pos M)]

/-- (4) (ア) S(0) = 1 - log 2。 -/
theorem part4_1 : S 0 = 1 - log 2 := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  have h2 : log (1 / (1 + 1)) = -log 2 := by
    rw [← log_inv]
    norm_num
  rw [S_eq le_rfl, exp_zero, h2, h4]
  ring

/-- (4) (イ) M → ∞ のとき S(M) → 3 - log 4。 -/
theorem part4_2 : Tendsto S atTop (𝓝 (3 - log 4)) := by
  -- M → ∞ のとき 4/(e^M + 1) → 0，e^M/(e^M + 1) = 1 - 1/(e^M + 1) → 1
  have h (c : ℝ) : Tendsto (fun M ↦ c / (exp M + 1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_exp_atTop).const_div_atTop c
  have h1 : Tendsto (fun M ↦ exp M / (exp M + 1)) atTop (𝓝 1) := by
    have := (h 1).const_sub 1
    rw [sub_zero] at this
    refine this.congr fun M ↦ ?_
    have h0 : exp M + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 := ((h 4).const_sub (3 - log 4)).sub (h1.log one_ne_zero)
  rw [log_one, sub_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with M hM
  exact (S_eq hM).symm

namespace Alt.Quadratic

/-- s = 1/(eˣ + 1) とおくと f(x) = 3s - 4s² = 9/16 - 4(s - 3/8)²（s の2次関数）。 -/
theorem f_eq (x : ℝ) : f x = 9 / 16 - 4 * (1 / (exp x + 1) - 3 / 8) ^ 2 := by
  have h0 : exp x + 1 ≠ 0 := by positivity
  rw [f]
  field_simp
  ring

/-- 0 < s < 1 のとき，s = 1/(eˣ + 1) となる x がある（x = log(1/s - 1)）。 -/
theorem exists_eq {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ∃ x, 1 / (exp x + 1) = s := by
  refine ⟨log (1 / s - 1), ?_⟩
  rw [exp_log (sub_pos.2 (one_lt_one_div h0 h1)), sub_add_cancel, one_div_one_div]

/-- s = 1/(eˣ + 1) は x について減少。 -/
theorem strictAnti_s : StrictAnti fun x : ℝ ↦ 1 / (exp x + 1) := fun x y h ↦
  one_div_lt_one_div_of_lt (by positivity) (by linarith [exp_lt_exp.2 h])

/-- (1) 別解（2次関数に帰着）：f(x) の極大値は 9/16 で，極小値はない。 -/
theorem part1 :
    f '' {x | IsLocalMax f x} = {9 / 16} ∧ f '' {x | IsLocalMin f x} = ∅ := by
  -- s ≤ 3/8 の側では s が減ると，s ≥ 3/8 の側では s が増えると，f の値は小さくなる
  have hR (x : ℝ) (h : 1 / (exp x + 1) ≤ 3 / 8) : ∀ y > x, f y < f x := fun y hy ↦ by
    have : 1 / (exp y + 1) < 1 / (exp x + 1) := strictAnti_s hy
    rw [f_eq, f_eq]
    nlinarith
  have hL (x : ℝ) (h : 3 / 8 ≤ 1 / (exp x + 1)) : ∀ y < x, f y < f x := fun y hy ↦ by
    have : 1 / (exp x + 1) < 1 / (exp y + 1) := strictAnti_s hy
    rw [f_eq, f_eq]
    nlinarith
  constructor
  · ext y
    constructor
    · -- s ≠ 3/8 の点では，s を 3/8 に近づける側で f の値が大きくなるので極大でない
      rintro ⟨x, hx, rfl⟩
      have hc : ContinuousAt (fun x : ℝ ↦ 1 / (exp x + 1)) x :=
        ContinuousAt.div₀ (by fun_prop) (by fun_prop) (by positivity)
      rcases lt_trichotomy (1 / (exp x + 1)) (3 / 8) with h | h | h
      · refine absurd hx (NyushiMath.not_isLocalMax_of_left ?_)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hc.eventually (gt_mem_nhds h))] with y hy hy'
        have : 1 / (exp x + 1) < 1 / (exp y + 1) := strictAnti_s hy
        rw [f_eq, f_eq]
        nlinarith
      · rw [f_eq, h]
        norm_num
      · refine absurd hx (NyushiMath.not_isLocalMax_of_right ?_)
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds h))] with y hy hy'
        have : 1 / (exp y + 1) < 1 / (exp x + 1) := strictAnti_s hy
        rw [f_eq, f_eq]
        nlinarith
    · rintro rfl
      obtain ⟨x, hx⟩ := exists_eq (s := 3 / 8) (by norm_num) (by norm_num)
      have hfx : f x = 9 / 16 := by rw [f_eq, hx]; norm_num
      refine ⟨x, Eventually.of_forall fun y ↦ ?_, hfx⟩
      rw [hfx, f_eq]
      linarith [sq_nonneg (1 / (exp y + 1) - 3 / 8)]
  · refine image_eq_empty.2 (eq_empty_of_forall_notMem fun x hx ↦ ?_)
    rcases le_total (1 / (exp x + 1)) (3 / 8) with h | h
    · exact NyushiMath.not_isLocalMin_of_right
        (eventually_nhdsWithin_of_forall fun y hy ↦ hR x h y hy) hx
    · exact NyushiMath.not_isLocalMin_of_left
        (eventually_nhdsWithin_of_forall fun y hy ↦ hL x h y hy) hx

/-- (2) 別解（2次関数に帰着）：y = f(x) の値域は，0 < s < 1 における 9/16 - 4(s - 3/8)² の値域
-1 < y ≤ 9/16。 -/
theorem part2 : range f = Ioc (-1) (9 / 16) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h0 : 0 < 1 / (exp x + 1) := by positivity
    have h1 : 1 / (exp x + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [exp_pos x]
    rw [f_eq]
    constructor <;> nlinarith
  · -- y = 9/16 - 4(s - 3/8)² を満たす s = 3/8 + √(9/16 - y)/2 は 0 < s < 1 の範囲にある
    rintro ⟨h₁, h₂⟩
    have hsq := sq_sqrt (sub_nonneg.2 h₂)
    have hlt : √(9 / 16 - y) < 5 / 4 := (sqrt_lt' (by norm_num)).2 (by linarith)
    obtain ⟨x, hx⟩ := exists_eq (s := 3 / 8 + √(9 / 16 - y) / 2)
      (by linarith [sqrt_nonneg (9 / 16 - y)]) (by linarith)
    refine ⟨x, ?_⟩
    rw [f_eq, hx]
    linarith

end Alt.Quadratic

end NyushiMath.UEC.Y2026.Science.Problem02
