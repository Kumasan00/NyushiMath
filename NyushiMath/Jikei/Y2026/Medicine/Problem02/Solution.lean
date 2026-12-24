module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 東京慈恵会医科大学 2026年度入試 医学科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Jikei/Y2026/Medicine/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.Jikei.Y2026.Medicine.Problem02

open MeasureTheory Filter Topology Real

/-- 関数 f_n(x) = e^(-nx) + x - 1。 -/
noncomputable def f (n : ℕ) (x : ℝ) : ℝ := exp (-n * x) + x - 1

/-- 曲線 y = f_n(x)。 -/
def curve (n : ℕ) : Set (ℝ × ℝ) := {p | p.2 = f n p.1}

/-- x 軸。 -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- 曲線 y = f_n(x) と x 軸で囲まれた部分：曲線上にも x 軸上にもない点のうち，曲線と x 軸を
横切らずに行ける範囲（曲線と x 軸の和集合の補集合の連結成分）が有界であるもの全体の閉包
（囲まれた部分は境界を含む）。 -/
def region (n : ℕ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ curve n ∪ xAxis ∧
    Bornology.IsBounded (connectedComponentIn (curve n ∪ xAxis)ᶜ p)}

/-- 囲まれた部分の面積 S_n（問題文では n ≥ 2。極限をとるので n = 0, 1 での値は影響しない）。 -/
noncomputable def S (n : ℕ) : ℝ := (volume (region n)).toReal

/-- f_n は連続。 -/
theorem continuous_f (n : ℕ) : Continuous (f n) := by
  unfold f
  fun_prop

/-- f_n'(x) = -n e^(-nx) + 1。 -/
theorem hasDerivAt_f (n : ℕ) (x : ℝ) : HasDerivAt (f n) (-n * exp (-n * x) + 1) x := by
  have h := ((((hasDerivAt_id x).const_mul (-n : ℝ)).exp).add (hasDerivAt_id x)).sub_const 1
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- 増減表（左側）：n ≧ 1 のとき，f_n は x ≦ (log n)/n で狭義単調減少。 -/
theorem strictAntiOn_f {n : ℕ} (hn : 0 < n) : StrictAntiOn (f n) (Set.Iic (log n / n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine strictAntiOn_of_deriv_neg (convex_Iic _) (continuous_f n).continuousOn fun x hx ↦ ?_
  rw [interior_Iic, Set.mem_Iio, lt_div_iff₀ hn'] at hx
  rw [(hasDerivAt_f n x).deriv]
  -- e^(-nx) > e^(-log n) = 1/n
  have h : (n : ℝ)⁻¹ < exp (-n * x) := by
    rw [← exp_log hn', ← exp_neg, exp_log hn']
    exact exp_lt_exp.2 (by linarith)
  have := mul_lt_mul_of_pos_left h hn'
  rw [mul_inv_cancel₀ hn'.ne'] at this
  linarith

/-- 増減表（右側）：n ≧ 1 のとき，f_n は x ≧ (log n)/n で狭義単調増加。 -/
theorem strictMonoOn_f {n : ℕ} (hn : 0 < n) : StrictMonoOn (f n) (Set.Ici (log n / n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_f n).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi, div_lt_iff₀ hn'] at hx
  rw [(hasDerivAt_f n x).deriv]
  -- e^(-nx) < e^(-log n) = 1/n
  have h : exp (-n * x) < (n : ℝ)⁻¹ := by
    rw [← exp_log hn', ← exp_neg, exp_log hn']
    exact exp_lt_exp.2 (by linarith)
  have := mul_lt_mul_of_pos_left h hn'
  rw [mul_inv_cancel₀ hn'.ne'] at this
  linarith

/-- f_n(0) = 0。 -/
theorem f_zero (n : ℕ) : f n 0 = 0 := by simp [f]

/-- n ≧ 2 のとき，f_n(x) = 0 は (log n)/n < x < 1 の範囲に解 α をもち，f_n(x) は 0 < x < α で負，
x < 0 と x > α で正（増減表と中間値の定理）。 -/
theorem exists_root {n : ℕ} (hn : 2 ≤ n) :
    ∃ α, 0 < α ∧ log n / n < α ∧ α < 1 ∧ f n α = 0 ∧ (∀ x ∈ Set.Ioo 0 α, f n x < 0) ∧
      ∀ x, x ∉ Set.Icc 0 α → 0 < f n x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by lia)
  have hanti := strictAntiOn_f (n := n) (by lia)
  have hmono := strictMonoOn_f (n := n) (by lia)
  -- 0 < (log n)/n < 1
  have hb0 : 0 < log n / n := div_pos (log_pos (by exact_mod_cast hn)) hn'
  have hb1 : log n / n < 1 := (div_lt_one hn').2 (by linarith [log_le_sub_one_of_pos hn'])
  -- f_n((log n)/n) < f_n(0) = 0，f_n(1) = e^(-n) > 0
  have hfb : f n (log n / n) < 0 := by
    simpa only [f_zero] using hanti (Set.mem_Iic.2 hb0.le) (Set.mem_Iic.2 le_rfl) hb0
  have hf1 : 0 < f n 1 := by
    have := exp_pos (-n * 1 : ℝ)
    unfold f
    linarith
  obtain ⟨α, hα, hfα⟩ := intermediate_value_Ioo hb1.le (continuous_f n).continuousOn ⟨hfb, hf1⟩
  refine ⟨α, hb0.trans hα.1, hα.1, hα.2, hfα, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases le_total x (log n / n) with h | h
    · simpa only [f_zero] using hanti (Set.mem_Iic.2 hb0.le) (Set.mem_Iic.2 h) hx.1
    · simpa only [hfα] using hmono (Set.mem_Ici.2 h) (Set.mem_Ici.2 hα.1.le) hx.2
  · rcases not_and_or.1 hx with h | h <;> push Not at h
    · simpa only [f_zero] using
        hanti (Set.mem_Iic.2 (h.trans hb0).le) (Set.mem_Iic.2 hb0.le) h
    · simpa only [hfα] using
        hmono (Set.mem_Ici.2 hα.1.le) (Set.mem_Ici.2 (hα.1.trans h).le) h

/-- 囲まれた部分は 0 ≦ x ≦ α，f_n(x) ≦ y ≦ 0 の部分なので，S_n = ∫_0^α (-f_n(x)) dx。 -/
theorem S_eq_integral {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hfα : f n α = 0)
    (hneg : ∀ x ∈ Set.Ioo 0 α, f n x < 0) (hpos : ∀ x, x ∉ Set.Icc 0 α → 0 < f n x) :
    S n = ∫ x in (0)..α, -f n x := by
  have hregion : region n = {p | p.1 ∈ Set.Icc 0 α ∧ p.2 ∈ Set.Icc (f n p.1) 0} :=
    NyushiMath.closure_enclosed_graph_union_graph (v := fun _ ↦ 0) (continuous_f n)
      continuous_const (fun _ ↦ Iff.rfl) hα0 hneg (f_zero n) hfα
      fun x hx ↦ (hpos x hx).ne'
  have hle (x : ℝ) (hx : x ∈ Set.Icc 0 α) : f n x ≤ 0 := by
    rcases eq_or_lt_of_le hx.1 with rfl | h₀
    · exact (f_zero n).le
    rcases eq_or_lt_of_le hx.2 with rfl | h₁
    · exact hfα.le
    exact (hneg x ⟨h₀, h₁⟩).le
  rw [S, hregion, NyushiMath.area_between hα0.le (continuous_f n).integrableOn_Icc
    continuous_const.integrableOn_Icc hle]
  simp only [zero_sub]

/-- n ≧ 1 のとき，∫_0^c (-f_n(x)) dx = (e^(-nc) - 1)/n - c²/2 + c。 -/
theorem integral_neg_f {n : ℕ} (hn : 0 < n) (c : ℝ) :
    ∫ x in (0)..c, -f n x = (exp (-n * c) - 1) / n - c ^ 2 / 2 + c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- 原始関数は e^(-nx)/n - x²/2 + x
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ exp (-n * x) / n - x ^ 2 / 2 + x) (-f n x) x := by
    have h := ((((((hasDerivAt_id x).const_mul (-n : ℝ)).exp).div_const (n : ℝ)).sub
      ((hasDerivAt_pow 2 x).div_const 2)).add (hasDerivAt_id x))
    refine h.congr_deriv ?_
    simp only [id, f]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((continuous_f n).neg.intervalIntegrable _ _)]
  simp only [mul_zero, exp_zero]
  ring

/-- e^(-nα) = 1 - α を使って，S_n = -α/n - α²/2 + α。 -/
theorem S_eq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hfα : f n α = 0)
    (hneg : ∀ x ∈ Set.Ioo 0 α, f n x < 0) (hpos : ∀ x, x ∉ Set.Icc 0 α → 0 < f n x) :
    S n = -(α / n) - α ^ 2 / 2 + α := by
  have hα : exp (-n * α) - 1 = -α := by
    unfold f at hfα
    linarith
  rw [S_eq_integral hα0 hfα hneg hpos, integral_neg_f hn, hα, neg_div]

/-- (log n)/n < α より，α = 1 - e^(-nα) > 1 - e^(-log n) = 1 - 1/n。 -/
theorem one_sub_inv_lt {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : log n / n < α) (hfα : f n α = 0) :
    1 - (n : ℝ)⁻¹ < α := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog := (div_lt_iff₀ hn').1 hα
  have hexp : exp (-n * α) < (n : ℝ)⁻¹ := by
    rw [← exp_log hn', ← exp_neg, exp_log hn']
    exact exp_lt_exp.2 (by linarith)
  unfold f at hfα
  linarith

/-- α_n が f_n(x) = 0 の 0 以外の解のとき，1 - 1/n < α_n < 1 より α_n → 1（はさみうち）。 -/
theorem tendsto_root {α : ℕ → ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → log n / n < α n ∧ α n < 1 ∧ f n (α n) = 0) :
    Tendsto α atTop (𝓝 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (one_sub_inv_lt (by lia) (h n hn).1 (h n hn).2.2).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (h n hn).2.1.le

/-- n → ∞ のとき S_n → 1/2。 -/
theorem main : Tendsto S atTop (𝓝 (1 / 2)) := by
  -- n ≧ 2 で f_n(x) = 0 の 0 以外の解 α_n をとる
  choose! α hα0 hlog hα1 hfα hneg hpos using fun n (hn : 2 ≤ n) ↦ exists_root hn
  have hα := tendsto_root fun n hn ↦ ⟨hlog n hn, hα1 n hn, hfα n hn⟩
  -- S_n = -α_n/n - α_n²/2 + α_n → -0 - 1/2 + 1
  have hlim : Tendsto (fun n : ℕ ↦ -(α n / n) - α n ^ 2 / 2 + α n) atTop (𝓝 (1 / 2)) := by
    have := (((hα.div_atTop tendsto_natCast_atTop_atTop).neg).sub
      ((hα.pow 2).div_const 2)).add hα
    convert this using 2
    norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (S_eq (by lia) (hα0 n hn) (hfα n hn) (hneg n hn) (hpos n hn)).symm

namespace Alt.Squeeze

/-- 上からの評価：-f_n(x) = 1 - x - e^(-nx) ≦ 1 - x なので，S_n ≦ ∫_0^1 (1 - x) dx = 1/2
（囲まれた部分は，直線 y = x - 1 と両軸で囲まれた三角形に含まれる）。 -/
theorem S_le {n : ℕ} (hn : 2 ≤ n) : S n ≤ 1 / 2 := by
  obtain ⟨α, hα0, -, hα1, hfα, hneg, hpos⟩ := exists_root hn
  have hcont : Continuous fun x : ℝ ↦ 1 - x := by fun_prop
  calc S n = ∫ x in (0)..α, -f n x := S_eq_integral hα0 hfα hneg hpos
    _ ≤ ∫ x in (0)..α, (1 - x) :=
        intervalIntegral.integral_mono_on hα0.le ((continuous_f n).neg.intervalIntegrable _ _)
          (hcont.intervalIntegrable _ _) fun x _ ↦ by
            have := exp_pos (-n * x : ℝ)
            unfold f
            linarith
    _ ≤ ∫ x in (0)..1, (1 - x) := by
        refine intervalIntegral.integral_mono_interval le_rfl hα0.le hα1.le ?_
          (hcont.intervalIntegrable _ _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact sub_nonneg.2 hx.2
    _ = 1 / 2 := by
        rw [intervalIntegral.integral_sub (by simp) (by simp)]
        norm_num

/-- n ≧ 2 のとき f_n(1 - 1/n) = e^(-(n - 1)) - 1/n < 0（e^(n - 1) > n による）。 -/
theorem f_one_sub_inv_neg {n : ℕ} (hn : 2 ≤ n) : f n (1 - (n : ℝ)⁻¹) < 0 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hlt : (n : ℝ) < exp (n - 1) := by
    simpa using add_one_lt_exp (x := (n : ℝ) - 1) (by linarith)
  have hexp : exp (-n * (1 - (n : ℝ)⁻¹)) < (n : ℝ)⁻¹ := by
    rw [show -(n : ℝ) * (1 - (n : ℝ)⁻¹) = -(n - 1) by
      linear_combination mul_inv_cancel₀ hn'.ne', exp_neg]
    exact inv_strictAnti₀ hn' hlt
  unfold f
  linarith

/-- 下からの評価：0 < x ≦ 1 - 1/n で f_n(x) < 0 なので，c = 1 - 1/n とすると
S_n ≧ ∫_0^c (-f_n(x)) dx ≧ c - c²/2 - 1/n。 -/
theorem le_S {n : ℕ} (hn : 2 ≤ n) :
    (1 - (n : ℝ)⁻¹) - (1 - (n : ℝ)⁻¹) ^ 2 / 2 - (n : ℝ)⁻¹ ≤ S n := by
  obtain ⟨α, hα0, -, -, hfα, hneg, hpos⟩ := exists_root hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by lia)
  set c := 1 - (n : ℝ)⁻¹ with hc
  -- f_n(c) < 0 なので 0 ≦ c ≦ α
  have hcα : c ∈ Set.Icc 0 α := by
    by_contra hx
    exact (hpos c hx).not_gt (f_one_sub_inv_neg hn)
  have hint : c - c ^ 2 / 2 - (n : ℝ)⁻¹ ≤ ∫ x in (0)..c, -f n x := by
    rw [integral_neg_f (by lia), sub_div, one_div]
    have := div_pos (exp_pos (-n * c : ℝ)) hn'
    linarith
  rw [S_eq_integral hα0 hfα hneg hpos]
  refine hint.trans (intervalIntegral.integral_mono_interval le_rfl hcα.1 hcα.2 ?_
    ((continuous_f n).neg.intervalIntegrable _ _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hxα
  · simp [hfα]
  · exact neg_nonneg.2 (hneg x ⟨hx.1, hxα⟩).le

/-- 別解（面積のはさみうち）：n → ∞ のとき S_n → 1/2。f_n(x) = 0 の解の極限を求めずに，
S_n を上下から直接評価する。 -/
theorem main : Tendsto S atTop (𝓝 (1 / 2)) := by
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hlow : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) - (1 - (n : ℝ)⁻¹) ^ 2 / 2 - (n : ℝ)⁻¹) atTop
      (𝓝 (1 / 2)) := by
    have := ((hc.const_sub 1).sub (((hc.const_sub 1).pow 2).div_const 2)).sub hc
    convert this using 2
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact le_S hn
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact S_le hn

end Alt.Squeeze

end NyushiMath.Jikei.Y2026.Medicine.Problem02
