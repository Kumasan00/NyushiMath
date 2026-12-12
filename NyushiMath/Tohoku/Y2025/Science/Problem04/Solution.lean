module

public import Mathlib
import NyushiMath.Lib.Area

/-!
# 東北大学 2025年度入試 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Tohoku/Y2025/Science/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.Tohoku.Y2025.Science.Problem04

open MeasureTheory Filter Topology Real

/-- 関数 f(x) = n log x（定義域は x > 0）。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := n * log x

/-- 関数 g(x) = a xⁿ。 -/
def g (n : ℕ) (a x : ℝ) : ℝ := a * x ^ n

/-- 曲線 y = h(x) の x = t における接線：点 (t, h(t)) を通り，傾きが微分係数 h'(t) の直線。 -/
noncomputable def tangent (h : ℝ → ℝ) (t : ℝ) : Set (ℝ × ℝ) :=
  {X | X.2 = deriv h t * (X.1 - t) + h t}

/-- 条件：曲線 y = f(x) と y = g(x) が x = t（t > 0）に共有点をもち，その共有点における
2つの曲線の接線が一致する。 -/
def CommonTangent (n : ℕ) (a t : ℝ) : Prop :=
  0 < t ∧ f n t = g n a t ∧ tangent (f n) t = tangent (g n a) t

/-- 2つの曲線と x 軸で囲まれた部分（t は共有点の x 座標）：0 < x ≤ t で，x 軸と y = f(x) の
上側，y = g(x) の下側にある点全体。 -/
def region (n : ℕ) (a t : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioc 0 t ∧ 0 ≤ p.2 ∧ f n p.1 ≤ p.2 ∧ p.2 ≤ g n a p.1}

/-- 囲まれた部分の面積。 -/
noncomputable def area (n : ℕ) (a t : ℝ) : ℝ := (volume (region n a t)).toReal

/-- t > 0 のとき f'(t) = n/t。 -/
theorem deriv_f (n : ℕ) {t : ℝ} (ht : 0 < t) : deriv (f n) t = n / t := by
  have h := ((hasDerivAt_log ht.ne').const_mul (n : ℝ)).deriv
  rw [show (fun x ↦ (n : ℝ) * log x) = f n from rfl] at h
  rw [h, div_eq_mul_inv]

/-- g'(t) = a n tⁿ⁻¹。 -/
theorem deriv_g (n : ℕ) (a t : ℝ) : deriv (g n a) t = a * (n * t ^ (n - 1)) := by
  have h := ((hasDerivAt_pow n t).const_mul a).deriv
  rw [show (fun x ↦ a * x ^ n) = g n a from rfl] at h
  exact h

/-- 2曲線が x = t に共有点をもつとき，そこでの接線が一致するのは微分係数が等しいとき。 -/
theorem tangent_eq_iff {h k : ℝ → ℝ} {t : ℝ} (hhk : h t = k t) :
    tangent h t = tangent k t ↔ deriv h t = deriv k t := by
  constructor
  · intro heq
    have hmem : ((t + 1, deriv h t * (t + 1 - t) + h t) : ℝ × ℝ) ∈ tangent k t := by
      rw [← heq]
      rfl
    change deriv h t * (t + 1 - t) + h t = deriv k t * (t + 1 - t) + k t at hmem
    rw [hhk] at hmem
    linarith
  · intro hd
    unfold tangent
    rw [hd, hhk]

/-- 条件は f(t) = g(t)，f'(t) = g'(t)，すなわち n log t = a tⁿ，n/t = a n tⁿ⁻¹（t > 0）。 -/
theorem commonTangent_iff (n : ℕ) (a t : ℝ) :
    CommonTangent n a t ↔
      0 < t ∧ n * log t = a * t ^ n ∧ (n : ℝ) / t = a * (n * t ^ (n - 1)) := by
  constructor
  · rintro ⟨ht, hfg, htan⟩
    rw [tangent_eq_iff hfg, deriv_f n ht, deriv_g] at htan
    exact ⟨ht, hfg, htan⟩
  · rintro ⟨ht, hfg, hd⟩
    refine ⟨ht, hfg, ?_⟩
    rw [tangent_eq_iff hfg, deriv_f n ht, deriv_g]
    exact hd

/-- t > 0 のとき，n/t = a n tⁿ⁻¹ ⟺ a tⁿ = 1。 -/
theorem slope_eq_iff {n : ℕ} (hn : 0 < n) {a t : ℝ} (ht : 0 < t) :
    (n : ℝ) / t = a * (n * t ^ (n - 1)) ↔ a * t ^ n = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hpow : t ^ n = t ^ (n - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [div_eq_iff ht.ne', hpow,
    show a * (n * t ^ (n - 1)) * t = n * (a * (t ^ (n - 1) * t)) by ring]
  constructor
  · intro h
    exact (mul_eq_left₀ hn').1 h.symm
  · intro h
    rw [h, mul_one]

/-- t > 0 のとき，n log t = 1 ⟺ t = e^(1/n)。 -/
theorem log_eq_one_iff {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    n * log t = 1 ↔ t = exp (1 / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    rw [← exp_log ht, show log t = 1 / n by field_simp; linarith]
  · rintro rfl
    rw [log_exp]
    field_simp

/-- a (e^(1/n))ⁿ = 1 ⟺ a = 1/e。 -/
theorem mul_exp_pow_eq_one_iff {n : ℕ} (hn : 0 < n) (a : ℝ) :
    a * exp (1 / n) ^ n = 1 ↔ a = 1 / exp 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← exp_nat_mul, mul_one_div_cancel hn', eq_div_iff (exp_pos 1).ne']

/-- 条件は t = e^(1/n)，a = 1/e と同値。 -/
theorem commonTangent_iff_eq {n : ℕ} (hn : 0 < n) (a t : ℝ) :
    CommonTangent n a t ↔ t = exp (1 / n) ∧ a = 1 / exp 1 := by
  rw [commonTangent_iff]
  constructor
  · rintro ⟨ht, hfg, hd⟩
    rw [slope_eq_iff hn ht] at hd
    rw [hd, log_eq_one_iff hn ht] at hfg
    subst hfg
    exact ⟨rfl, (mul_exp_pow_eq_one_iff hn a).1 hd⟩
  · rintro ⟨rfl, rfl⟩
    have hd : 1 / exp 1 * exp (1 / n) ^ n = 1 := (mul_exp_pow_eq_one_iff hn _).2 rfl
    refine ⟨exp_pos _, ?_, (slope_eq_iff hn (exp_pos _)).2 hd⟩
    rw [hd, log_eq_one_iff hn (exp_pos _)]

/-- (1) 2曲線が共有点をもち，そこで接線が一致するのは a = 1/e のときである。 -/
theorem part1 (n : ℕ) (hn : 0 < n) (a : ℝ) (_ha : 0 < a) :
    (∃ t, CommonTangent n a t) ↔ a = 1 / exp 1 := by
  constructor
  · rintro ⟨t, ht⟩
    exact ((commonTangent_iff_eq hn a t).1 ht).2
  · intro ha'
    exact ⟨exp (1 / n), (commonTangent_iff_eq hn a _).2 ⟨rfl, ha'⟩⟩

/-- a = 1/e のとき，h(x) = g(x) - f(x) の導関数は h'(x) = n xⁿ⁻¹/e - n/x（x > 0）。 -/
theorem hasDerivAt_g_sub_f (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ g n (1 / exp 1) x - f n x)
      (1 / exp 1 * (n * x ^ (n - 1)) - n * x⁻¹) x :=
  ((hasDerivAt_pow n x).const_mul _).sub ((hasDerivAt_log hx.ne').const_mul _)

/-- h'(x) = n(xⁿ - e)/(e x)（x > 0）。 -/
theorem g_sub_f_deriv_eq {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    1 / exp 1 * (n * x ^ (n - 1)) - n * x⁻¹ = n * (x ^ n - exp 1) / (exp 1 * x) := by
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  have hx' : x ≠ 0 := hx.ne'
  have hpow : x ^ n = x ^ (n - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow]
  field_simp

/-- (e^(1/n))ⁿ = e。 -/
theorem exp_one_div_pow {n : ℕ} (hn : 0 < n) : exp (1 / n) ^ n = exp 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← exp_nat_mul, mul_one_div_cancel hn']

/-- 0 < x < e^(1/n) では xⁿ < e より h'(x) < 0 なので，h は 0 < x ≤ e^(1/n) で減少する。 -/
theorem g_sub_f_antitoneOn {n : ℕ} (hn : 0 < n) :
    AntitoneOn (fun x ↦ g n (1 / exp 1) x - f n x) (Set.Ioc 0 (exp (1 / n))) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (fun x hx ↦ (hasDerivAt_g_sub_f n hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_g_sub_f n (interior_subset hx : x ∈ Set.Ioc _ _).1).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [g_sub_f_deriv_eq hn hx.1]
  have hxn : x ^ n ≤ exp 1 := by
    rw [← exp_one_div_pow hn]
    exact pow_le_pow_left₀ hx.1.le hx.2.le n
  have hpos : 0 < exp 1 * x := mul_pos (exp_pos 1) hx.1
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.2 hxn)) hpos.le

/-- x > e^(1/n) では xⁿ > e より h'(x) > 0 なので，h は x ≥ e^(1/n) で増加する。 -/
theorem g_sub_f_monotoneOn {n : ℕ} (hn : 0 < n) :
    MonotoneOn (fun x ↦ g n (1 / exp 1) x - f n x) (Set.Ici (exp (1 / n))) := by
  have ht : 0 < exp (1 / (n : ℝ)) := exp_pos _
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
    (fun x hx ↦ (hasDerivAt_g_sub_f n (ht.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_g_sub_f n
      (ht.trans_le (interior_subset hx : x ∈ Set.Ici _))).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := ht.trans hx
  rw [g_sub_f_deriv_eq hn hx0]
  have hxn : exp 1 ≤ x ^ n := by
    rw [← exp_one_div_pow hn]
    exact pow_le_pow_left₀ ht.le hx.le n
  have hpos : 0 < exp 1 * x := mul_pos (exp_pos 1) hx0
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.2 hxn)) hpos.le

/-- 共有点 x = e^(1/n) で h(e^(1/n)) = 0。 -/
theorem g_sub_f_at_tangent {n : ℕ} (hn : 0 < n) :
    g n (1 / exp 1) (exp (1 / n)) - f n (exp (1 / n)) = 0 :=
  sub_eq_zero.2 ((commonTangent_iff_eq hn _ _).2 ⟨rfl, rfl⟩).2.1.symm

/-- a = 1/e のとき，x > 0 で h(x) = g(x) - f(x) ≥ h(e^(1/n)) = 0，すなわち f(x) ≤ g(x)。 -/
theorem f_le_g (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) : f n x ≤ g n (1 / exp 1) x := by
  have ht : 0 < exp (1 / (n : ℝ)) := exp_pos _
  have h0 := g_sub_f_at_tangent hn
  rcases le_total x (exp (1 / n)) with h | h
  · have hh := g_sub_f_antitoneOn hn ⟨hx, h⟩ ⟨ht, le_rfl⟩ h
    dsimp only at hh
    linarith
  · have hh := g_sub_f_monotoneOn hn (Set.mem_Ici.2 le_rfl) h h
    dsimp only at hh
    linarith

/-- 囲まれた部分は 0 < x ≤ t で max(0, f(x)) ≤ y ≤ g(x) の部分。 -/
theorem region_eq (n : ℕ) (a t : ℝ) :
    region n a t = {p | p.1 ∈ Set.Ioc 0 t ∧ p.2 ∈ Set.Icc (max 0 (f n p.1)) (g n a p.1)} := by
  ext p
  simp only [region, Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, and_assoc]

/-- 0 ≤ a，1 ≤ t で，1 ≤ x ≤ t において f(x) ≤ g(x) のとき，面積は
∫_0^t g(x) dx - ∫_1^t f(x) dx。 -/
theorem area_eq_integral (n : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t)
    (hfg : ∀ x ∈ Set.Icc 1 t, f n x ≤ g n a x) :
    area n a t = (∫ x in (0 : ℝ)..t, g n a x) - ∫ x in (1 : ℝ)..t, f n x := by
  have hgc : Continuous (g n a) := by unfold g; fun_prop
  have hfc : ContinuousOn (f n) (Set.Icc 1 t) := by
    unfold f
    exact continuousOn_const.mul (continuousOn_log.mono fun x hx ↦ by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (zero_lt_one.trans_le hx.1).ne')
  have hfm : Measurable (fun x ↦ max 0 (f n x)) := by unfold f; fun_prop
  -- 0 < x ≤ 1 では f(x) ≤ 0，1 < x ≤ t では f(x) ≥ 0。
  have h₁ : ∫⁻ x in Set.Ioc 0 1, ENNReal.ofReal (g n a x - max 0 (f n x)) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..1, g n a x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
      (hgc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
        unfold g; exact mul_nonneg ha (pow_nonneg hx.1.le n))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have : f n x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (log_nonpos hx.1.le hx.2)
    rw [max_eq_left this, sub_zero]
  have h₂ : ∫⁻ x in Set.Ioc 1 t, ENNReal.ofReal (g n a x - max 0 (f n x)) =
      ENNReal.ofReal (∫ x in (1 : ℝ)..t, (g n a x - f n x)) := by
    have hi : IntegrableOn (fun x ↦ g n a x - f n x) (Set.Icc 1 t) :=
      (hgc.continuousOn.sub hfc).integrableOn_Icc
    rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
      (hi.mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        sub_nonneg.2 (hfg x (Set.Ioc_subset_Icc_self hx)))]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have : 0 ≤ f n x := mul_nonneg (Nat.cast_nonneg n) (log_nonneg hx.1.le)
    rw [max_eq_right this]
  have hg₁ : 0 ≤ ∫ x in (0 : ℝ)..1, g n a x :=
    intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ by
      unfold g; exact mul_nonneg ha (pow_nonneg hx.1 n)
  have hg₂ : 0 ≤ ∫ x in (1 : ℝ)..t, (g n a x - f n x) :=
    intervalIntegral.integral_nonneg ht fun x hx ↦ sub_nonneg.2 (hfg x hx)
  rw [area, region_eq, NyushiMath.volume_between_cc hfm hgc.measurable measurableSet_Ioc,
    ← Set.Ioc_union_Ioc_eq_Ioc zero_le_one ht,
    lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), h₁, h₂,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hg₁, ENNReal.toReal_ofReal hg₂,
    intervalIntegral.integral_sub (hgc.intervalIntegrable 1 t)
      ((hfc.mono (Set.uIcc_of_le ht).subset).intervalIntegrable),
    ← intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable 0 1)
      (hgc.intervalIntegrable 1 t)]
  ring

/-- ∫_0^t g(x) dx = a tⁿ⁺¹/(n + 1)。 -/
theorem integral_g (n : ℕ) (a t : ℝ) :
    ∫ x in (0 : ℝ)..t, g n a x = a * (t ^ (n + 1) / (n + 1)) := by
  unfold g
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

/-- ∫_1^t f(x) dx = n (t log t - t + 1)。 -/
theorem integral_f (n : ℕ) (t : ℝ) :
    ∫ x in (1 : ℝ)..t, f n x = n * (t * log t - t + 1) := by
  unfold f
  rw [intervalIntegral.integral_const_mul, integral_log, log_one]
  ring

/-- (2) 2曲線と x 軸で囲まれた部分の面積は S_n = n²/(n + 1) e^(1/n) - n である。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (t : ℝ) (h : CommonTangent n a t) :
    area n a t = (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n := by
  obtain ⟨rfl, rfl⟩ := (commonTangent_iff_eq hn a t).1 h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : 1 ≤ exp (1 / (n : ℝ)) := one_le_exp (by positivity)
  rw [area_eq_integral n ha.le h1 fun x hx ↦ f_le_g n hn (zero_lt_one.trans_le hx.1),
    integral_g, integral_f, log_exp, pow_succ, ← exp_nat_mul, mul_one_div_cancel hn']
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  field_simp
  ring

/-- n(e^(1/n) - 1) = (e^(1/n) - e⁰)/(1/n - 0) → (eˣ)'(0) = 1（n → ∞）。 -/
theorem tendsto_mul_exp_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (exp (1 / n) - 1)) atTop (𝓝 1) := by
  have hd := (hasDerivAt_exp 0).tendsto_slope_zero_right
  rw [exp_zero] at hd
  have hn : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat,
      eventually_atTop.2 ⟨1, fun n hn ↦ by
        change 0 < 1 / (n : ℝ)
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity⟩⟩
  refine (hd.comp hn).congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, zero_add, smul_eq_mul]
  field_simp

/-- (3) (2) で求めた S_n について lim_{n → ∞} S_n = 0 である。 -/
theorem part3 (S : ℕ → ℝ)
    (hS : ∀ n, 0 < n → ∃ a t, 0 < a ∧ CommonTangent n a t ∧ S n = area n a t) :
    Tendsto S atTop (𝓝 0) := by
  -- S_n = -n/(n + 1) e^(1/n) + n(e^(1/n) - 1)。
  have hS' : ∀ᶠ n : ℕ in atTop,
      -((n : ℝ) / (n + 1) * exp (1 / n)) + n * (exp (1 / n) - 1) = S n := by
    refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    obtain ⟨a, t, ha, h, hSn⟩ := hS n hn
    rw [hSn, part2 n hn a ha t h]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hexp : Tendsto (fun n : ℕ ↦ exp (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_exp.tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
  have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul hexp).neg.add tendsto_mul_exp_sub_one
  rw [mul_one, neg_add_cancel] at h
  exact h.congr' hS'

namespace Alt.LogInequality

/-- a = 1/e のとき，x > 0 で f(x) ≤ g(x)：不等式 log y ≤ y - 1 に y = xⁿ/e を代入すると
n log x - 1 ≤ xⁿ/e - 1。 -/
theorem f_le_g (n : ℕ) {x : ℝ} (hx : 0 < x) : f n x ≤ g n (1 / exp 1) x := by
  have hy : 0 < x ^ n / exp 1 := by positivity
  have h := log_le_sub_one_of_pos hy
  rw [log_div (pow_pos hx n).ne' (exp_pos 1).ne', log_exp, log_pow] at h
  unfold f g
  linarith [show 1 / exp 1 * x ^ n = x ^ n / exp 1 by ring]

/-- (2) 別解（不等式 log y ≤ y - 1）：2曲線と x 軸で囲まれた部分の面積は
S_n = n²/(n + 1) e^(1/n) - n である。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (t : ℝ) (h : CommonTangent n a t) :
    area n a t = (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n := by
  obtain ⟨rfl, rfl⟩ := (commonTangent_iff_eq hn a t).1 h
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 : 1 ≤ exp (1 / (n : ℝ)) := one_le_exp (by positivity)
  rw [area_eq_integral n ha.le h1 fun x hx ↦
      LogInequality.f_le_g n (zero_lt_one.trans_le hx.1),
    integral_g, integral_f, log_exp, pow_succ, ← exp_nat_mul, mul_one_div_cancel hn']
  have he : exp 1 ≠ 0 := (exp_pos 1).ne'
  field_simp
  ring

end Alt.LogInequality

namespace Alt.IntegralInY

/-- x > 0 のとき f(x) ≤ y ⟺ x ≤ e^(y/n)（y = n log x を x について解くと x = e^(y/n)）。 -/
theorem f_le_iff {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    f n x ≤ y ↔ x ≤ exp (y / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold f
  rw [← le_div_iff₀' hn', log_le_iff_le_exp hx]

/-- x ≥ 0，y ≥ 0 のとき，a = 1/e で y ≤ g(x) ⟺ (ey)^(1/n) ≤ x
（y = xⁿ/e を x ≥ 0 について解くと x = (ey)^(1/n)）。 -/
theorem le_g_iff {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ≤ g n (1 / exp 1) x ↔ (exp 1 * y) ^ (n : ℝ)⁻¹ ≤ x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold g
  rw [one_div_mul_eq_div, le_div_iff₀' (exp_pos 1),
    rpow_inv_le_iff_of_pos (mul_nonneg (exp_pos 1).le hy) hx hn', rpow_natCast]

/-- y ≥ 0 で ey ≤ e^y（e^(y - 1) ≥ (y - 1) + 1）より (ey)^(1/n) ≤ e^(y/n)。 -/
theorem rpow_le_exp {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    (exp 1 * y) ^ (n : ℝ)⁻¹ ≤ exp (y / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : exp 1 * y ≤ exp y := by
    have h1 := add_one_le_exp (y - 1)
    rw [sub_add_cancel] at h1
    calc exp 1 * y ≤ exp 1 * exp (y - 1) := mul_le_mul_of_nonneg_left h1 (exp_pos 1).le
      _ = exp y := by rw [← exp_add, add_sub_cancel]
  rw [div_eq_mul_inv, exp_mul]
  exact rpow_le_rpow (mul_nonneg (exp_pos 1).le hy) h (inv_pos.2 hn').le

/-- 囲まれた部分は，0 ≤ y ≤ 1 で (ey)^(1/n) ≤ x ≤ e^(y/n) の部分から原点を除いたもの。 -/
theorem region_eq {n : ℕ} (hn : 0 < n) :
    region n (1 / exp 1) (exp (1 / n)) =
      {p : ℝ × ℝ | p.2 ∈ Set.Icc 0 1 ∧
        p.1 ∈ Set.Icc ((exp 1 * p.2) ^ (n : ℝ)⁻¹) (exp (p.2 / n))} \ {(0, 0)} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  ext ⟨x, y⟩
  simp only [region, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx, hxt⟩, hy, hf, hg⟩
    -- x ≤ e^(1/n) より y ≤ xⁿ/e ≤ 1。
    have hxn : x ^ n ≤ exp 1 := by
      rw [← exp_one_div_pow hn]
      exact pow_le_pow_left₀ hx.le hxt n
    have hy1 : y ≤ 1 := by
      unfold g at hg
      calc y ≤ 1 / exp 1 * x ^ n := hg
        _ ≤ 1 / exp 1 * exp 1 := by gcongr
        _ = 1 := one_div_mul_cancel (exp_pos 1).ne'
    exact ⟨⟨⟨hy, hy1⟩, (le_g_iff hn hx.le hy).1 hg, (f_le_iff hn hx y).1 hf⟩,
      fun h ↦ hx.ne' h.1⟩
  · rintro ⟨⟨⟨hy, hy1⟩, hl, hu⟩, h0⟩
    have hx : 0 < x := by
      rcases hy.lt_or_eq with hy' | rfl
      · exact (rpow_pos_of_pos (mul_pos (exp_pos 1) hy') _).trans_le hl
      · refine lt_of_le_of_ne ?_ fun h ↦ h0 ⟨h.symm, rfl⟩
        rwa [mul_zero, zero_rpow (inv_ne_zero hn'.ne')] at hl
    have hyt : exp (y / n) ≤ exp (1 / n) := exp_le_exp.2 (by gcongr)
    exact ⟨⟨hx, hu.trans hyt⟩, hy, (f_le_iff hn hx y).2 hu, (le_g_iff hn hx.le hy).2 hl⟩

/-- 面積を y で積分すると ∫_0^1 e^(y/n) dy - ∫_0^1 (ey)^(1/n) dy。 -/
theorem area_eq_integral {n : ℕ} (hn : 0 < n) :
    area n (1 / exp 1) (exp (1 / n)) =
      (∫ y in (0 : ℝ)..1, exp (y / n)) - ∫ y in (0 : ℝ)..1, (exp 1 * y) ^ (n : ℝ)⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfc : Continuous fun y : ℝ ↦ (exp 1 * y) ^ (n : ℝ)⁻¹ :=
    (continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr (inv_pos.2 hn').le
  have hgc : Continuous fun y : ℝ ↦ exp (y / n) := by fun_prop
  rw [area, IntegralInY.region_eq hn, measure_sdiff_null (measure_singleton _),
    NyushiMath.area_between_y hfc.measurable hgc.measurable zero_le_one hfc.integrableOn_Icc
      hgc.integrableOn_Icc fun y hy ↦ rpow_le_exp hn hy.1,
    intervalIntegral.integral_sub (hgc.intervalIntegrable 0 1) (hfc.intervalIntegrable 0 1)]

/-- ∫_0^1 e^(y/n) dy = n(e^(1/n) - 1)。 -/
theorem integral_exp_div {n : ℕ} (hn : 0 < n) :
    ∫ y in (0 : ℝ)..1, exp (y / n) = n * (exp (1 / n) - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_div exp hn', integral_exp, zero_div, exp_zero, smul_eq_mul]

/-- ∫_0^1 (ey)^(1/n) dy = e^(1/n) ∫_0^1 y^(1/n) dy = n/(n + 1) · e^(1/n)。 -/
theorem integral_mul_rpow {n : ℕ} (hn : 0 < n) :
    ∫ y in (0 : ℝ)..1, (exp 1 * y) ^ (n : ℝ)⁻¹ = n / (n + 1) * exp (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∫ y in (0 : ℝ)..1, (exp 1 * y) ^ (n : ℝ)⁻¹ =
      ∫ y in (0 : ℝ)..1, exp 1 ^ (n : ℝ)⁻¹ * y ^ (n : ℝ)⁻¹ := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    exact mul_rpow (exp_pos 1).le hy.1
  have hr : (n : ℝ)⁻¹ + 1 ≠ 0 := by positivity
  have hr' : -1 < (n : ℝ)⁻¹ := by linarith [inv_pos.2 hn']
  rw [h, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr'), one_rpow,
    zero_rpow hr, exp_one_rpow, one_div]
  field_simp
  ring

/-- (2) 別解（y で積分）：2曲線と x 軸で囲まれた部分の面積は
S_n = n²/(n + 1) e^(1/n) - n である。 -/
theorem part2 (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (t : ℝ) (h : CommonTangent n a t) :
    area n a t = (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n := by
  obtain ⟨rfl, rfl⟩ := (commonTangent_iff_eq hn a t).1 h
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [IntegralInY.area_eq_integral hn, integral_exp_div hn, integral_mul_rpow hn]
  field_simp
  ring

end Alt.IntegralInY

namespace Alt.Squeeze

/-- 0 < x < 1 で eˣ ≤ 1/(1 - x) より，n ≥ 2 のとき e^(1/n) ≤ n/(n - 1)。 -/
theorem exp_one_div_le {n : ℕ} (hn : 2 ≤ n) : exp (1 / (n : ℝ)) ≤ n / ((n : ℝ) - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) / n < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h := exp_bound_div_one_sub_of_interval (by positivity) h1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1' : 1 - 1 / (n : ℝ) ≠ 0 := (sub_pos.2 h1).ne'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  rwa [show 1 / (1 - 1 / (n : ℝ)) = n / ((n : ℝ) - 1) by
    rw [div_eq_div_iff h1' hn1]
    field_simp] at h

/-- n ≥ 2 のとき S_n = n²/(n + 1) e^(1/n) - n ≤ n²/(n + 1) · n/(n - 1) - n = n/(n² - 1)。 -/
theorem area_formula_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / ((n : ℝ) + 1) * exp (1 / (n : ℝ)) - n ≤ n / ((n : ℝ) ^ 2 - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hn3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hc : 0 ≤ (n : ℝ) ^ 2 / ((n : ℝ) + 1) := by positivity
  have key : (n : ℝ) ^ 2 / ((n : ℝ) + 1) * (n / ((n : ℝ) - 1)) - n = n / ((n : ℝ) ^ 2 - 1) := by
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left (exp_one_div_le hn) hc]

/-- n/(n² - 1) = (1/n)/(1 - (1/n)²) → 0/(1 - 0²) = 0（n → ∞）。 -/
theorem tendsto_div_sq_sub_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) ^ 2 - 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 := h.div (tendsto_const_nhds.sub (h.pow 2)) (by norm_num : (1 : ℝ) - 0 ^ 2 ≠ 0)
  rw [zero_div] at h2
  refine h2.congr' (eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hn4 : 1 - (1 / (n : ℝ)) ^ 2 ≠ 0 := by
    rw [div_pow, one_pow, one_sub_div (pow_ne_zero 2 hn0)]
    exact div_ne_zero hn3 (pow_ne_zero 2 hn0)
  rw [Pi.div_apply, div_eq_div_iff hn4 hn3]
  field_simp

/-- (3) 別解（はさみうちの原理）：(2) で求めた S_n について lim_{n → ∞} S_n = 0 である。 -/
theorem part3 (S : ℕ → ℝ)
    (hS : ∀ n, 0 < n → ∃ a t, 0 < a ∧ CommonTangent n a t ∧ S n = area n a t) :
    Tendsto S atTop (𝓝 0) := by
  -- 面積だから 0 ≤ S_n，n ≥ 2 で S_n ≤ n/(n² - 1)。
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_div_sq_sub_one
    (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) (eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
  · obtain ⟨a, t, -, -, hSn⟩ := hS n hn
    rw [hSn]
    exact ENNReal.toReal_nonneg
  · obtain ⟨a, t, ha, h, hSn⟩ := hS n (by omega)
    rw [hSn, part2 n (by omega) a ha t h]
    exact area_formula_le hn

end Alt.Squeeze

end NyushiMath.Tohoku.Y2025.Science.Problem04
