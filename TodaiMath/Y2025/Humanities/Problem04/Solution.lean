module

public import Mathlib

/-!
# 2025年度入試 文科 第4問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/TodaiMath/Y2025/Humanities/Problem04/README.md)
-/

@[expose] public section

namespace TodaiMath.Y2025.Humanities.Problem04

open MeasureTheory Set

/-- 連立不等式 y ≤ -x²/2 + 2, y ≥ |x² + a|, -1 ≤ x ≤ 1 の表す領域。 -/
def region (a : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ≤ -p.1 ^ 2 / 2 + 2 ∧ |p.1 ^ 2 + a| ≤ p.2 ∧ -1 ≤ p.1 ∧ p.1 ≤ 1}

/-- 領域の面積 S(a)。 -/
noncomputable def S (a : ℝ) : ℝ := (MeasureTheory.volume (region a)).toReal

/-- 領域の面積は，-1 ≤ x ≤ 1 での縦の幅 max(-x²/2 + 2 - |x² + a|, 0) の積分。 -/
theorem volume_region (a : ℝ) :
    volume (region a) = ∫⁻ x in Icc (-1) 1, ENNReal.ofReal (-x ^ 2 / 2 + 2 - |x ^ 2 + a|) := by
  have hm : MeasurableSet (region a) :=
    (measurableSet_le measurable_snd (by fun_prop)).inter
      ((measurableSet_le (by fun_prop) measurable_snd).inter
        ((measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst measurable_const)))
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, ← lintegral_indicator measurableSet_Icc]
  congr 1
  funext x
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · have : Prod.mk x ⁻¹' region a = Icc |x ^ 2 + a| (-x ^ 2 / 2 + 2) := by
      ext y
      simp only [region, mem_preimage, mem_ofPred_eq, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, hx.1, hx.2⟩⟩
    rw [this, Real.volume_Icc, indicator_of_mem hx]
  · have : Prod.mk x ⁻¹' region a = ∅ := by
      ext y
      simp only [region, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hx ⟨h.2.2.1, h.2.2.2⟩
    rw [this, measure_empty, indicator_of_notMem hx]

/-- 領域は有界なので面積は有限。 -/
theorem volume_region_ne_top (a : ℝ) : volume (region a) ≠ ⊤ := by
  refine ((Metric.isBounded_Icc ((-1, 0) : ℝ × ℝ) (1, 2)).subset fun p hp ↦ ?_).measure_lt_top.ne
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  have := abs_nonneg (p.1 ^ 2 + a)
  exact ⟨⟨h₃, by linarith⟩, ⟨h₄, by nlinarith⟩⟩

/-- 領域が大きいほど面積も大きい。 -/
theorem S_mono {a b : ℝ} (h : region a ⊆ region b) : S a ≤ S b :=
  ENNReal.toReal_mono (volume_region_ne_top b) (measure_mono h)

/-- (i) a ≤ -1 のとき，a が増えると下側の境界 |x² + a| は下に動くので，S(a) ≤ S(-1)。 -/
theorem region_subset_of_le_neg_one {a : ℝ} (ha : a ≤ -1) : region a ⊆ region (-1) := by
  rintro p ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨h₁, le_trans ?_ h₂, h₃, h₄⟩
  rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)]
  linarith

/-- (iii)(iv) a ≥ 0 のとき，a が増えると下側の境界 |x² + a| は上に動くので，S(a) ≤ S(0)。 -/
theorem region_subset_of_nonneg {a : ℝ} (ha : 0 ≤ a) : region a ⊆ region 0 := by
  rintro p ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨h₁, le_trans ?_ h₂, h₃, h₄⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  linarith

/-- 定積分 ∫_u^v (α + βx²) dx = α(v - u) + β(v³ - u³)/3。 -/
theorem integral_quad (α β u v : ℝ) :
    ∫ x in u..v, (α + β * x ^ 2) = α * (v - u) + β * (v ^ 3 - u ^ 3) / 3 := by
  have hd (x : ℝ) : HasDerivAt (fun x ↦ α * x + β * x ^ 3 / 3) (α + β * x ^ 2) x := by
    have := ((hasDerivAt_id x).const_mul α).add (((hasDerivAt_pow 3 x).const_mul β).div_const 3)
    convert this using 1
    · funext y
      simp
    · simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    ((by fun_prop : Continuous fun x : ℝ ↦ α + β * x ^ 2).intervalIntegrable _ _)]
  ring

/-- (ii) a = -τ²（0 ≤ τ ≤ 1）のとき，S(a) = 3 + 2τ² - 8τ³/3。
x = ±τ で |x² - τ²| の符号が変わるので，積分区間を [-1, -τ], [-τ, τ], [τ, 1] に分けて計算する。 -/
theorem S_eq {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1) : S (-τ ^ 2) = 3 + 2 * τ ^ 2 - 8 * τ ^ 3 / 3 := by
  set h : ℝ → ℝ := fun x ↦ -x ^ 2 / 2 + 2 - |x ^ 2 + -τ ^ 2| with hh
  have hc : Continuous h := by fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-1) 1)] h := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
    have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have : |x ^ 2 + -τ ^ 2| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    simp only [hh, Pi.zero_apply]
    linarith
  rw [S, volume_region, ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := -τ) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -τ) (b := τ)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  -- 外側では |x² - τ²| = x² - τ²，内側では |x² - τ²| = τ² - x²
  have e₁ : ∫ x in (-1)..(-τ), h x = ∫ x in (-1)..(-τ), ((2 + τ ^ 2) + (-3 / 2) * x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [hh]
    rw [abs_of_nonneg (by nlinarith [hx.1, hx.2])]
    ring
  have e₂ : ∫ x in (-τ)..τ, h x = ∫ x in (-τ)..τ, ((2 - τ ^ 2) + (1 / 2) * x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [hh]
    rw [abs_of_nonpos (by nlinarith [hx.1, hx.2])]
    ring
  have e₃ : ∫ x in τ..1, h x = ∫ x in τ..1, ((2 + τ ^ 2) + (-3 / 2) * x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h₁] at hx
    simp only [hh]
    rw [abs_of_nonneg (by nlinarith [hx.1, hx.2])]
    ring
  rw [e₁, e₂, e₃, integral_quad, integral_quad, integral_quad]
  ring

/-- 0 ≤ τ ≤ 1 での T(τ) = 3 + 2τ² - 8τ³/3 の最大値は T(1/2) = 19/6：
19/6 - T(τ) = (2τ - 1)²(4τ + 1)/6 ≥ 0。 -/
theorem T_le {τ : ℝ} (h₀ : 0 ≤ τ) : 3 + 2 * τ ^ 2 - 8 * τ ^ 3 / 3 ≤ 19 / 6 := by
  nlinarith [mul_nonneg (sq_nonneg (2 * τ - 1)) (by linarith : (0 : ℝ) ≤ 4 * τ + 1)]

/-- -2 ≤ a < 2 における S(a) の最大値は 19/6（a = -1/4 のとき）。 -/
theorem main : IsGreatest (S '' Set.Ico (-2) 2) (19 / 6) := by
  constructor
  · refine ⟨-(1 / 2) ^ 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [S_eq (by norm_num) (by norm_num)]
    norm_num
  · rintro _ ⟨a, -, rfl⟩
    rcases le_or_gt a (-1) with ha | ha
    · -- (i) S(a) ≤ S(-1) = T(1)
      have := S_mono (region_subset_of_le_neg_one ha)
      rw [show (-1 : ℝ) = -1 ^ 2 by norm_num, S_eq (by norm_num) le_rfl] at this
      linarith [T_le (τ := 1) (by norm_num)]
    rcases le_or_gt 0 a with ha' | ha'
    · -- (iii)(iv) S(a) ≤ S(0) = T(0)
      have := S_mono (region_subset_of_nonneg ha')
      rw [show (0 : ℝ) = -0 ^ 2 by norm_num, S_eq le_rfl (by norm_num)] at this
      linarith [T_le (τ := 0) le_rfl]
    · -- (ii) τ = √(-a) とおくと S(a) = T(τ)
      have hτ := Real.sq_sqrt (by linarith : 0 ≤ -a)
      have hτ₁ : Real.sqrt (-a) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
      rw [show a = -Real.sqrt (-a) ^ 2 by linarith, S_eq (Real.sqrt_nonneg _) hτ₁]
      exact T_le (Real.sqrt_nonneg _)

end TodaiMath.Y2025.Humanities.Problem04
