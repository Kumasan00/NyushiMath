module

public import Mathlib

/-!
# 正規分布

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 標準化：X が正規分布 N(m, σ²) に従うとき，Z = (X - m)/σ は標準正規分布 N(0, 1) に従う。
- 標準正規分布の対称性（正規分布表の使い方）：p(u) = P(0 ≦ Z ≦ u) とおくと，P(Z ≦ 0) = 1/2，
  P(-u ≦ Z ≦ v) = p(u) + p(v)，P(Z ≦ -u) = P(Z ≧ u) = 1/2 - p(u)（u，v ≧ 0）。
- 正規分布表の値：p(u) = (1/√(2π)) ∫₀ᵘ e^(-x²/2) dx を，e^(-x²/2) のべき級数を打ち切って項別積分した和で
  上下からはさむ。偶数項で打ち切ると下から，奇数項で打ち切ると上からの評価になる。

確率変数の確率は，その分布（Mathlib の `gaussianReal m v`。v は分散）で表し，正規分布表の値 p(u) は
`(gaussianReal 0 1).real (Set.Icc 0 u)` と書く。Mathlib には分布の変換（`gaussianReal_map_neg`・
`gaussianReal_map_sub_const`・`gaussianReal_map_div_const` など）がある。ここには，それを確率の形に
したものを置く。正規分布表の値は，受験では表を引いて使うもので，Mathlib にはその評価はない。
-/

@[expose] public section

namespace NyushiMath

open MeasureTheory ProbabilityTheory

/-- 標準化：X が N(m, σ²)（σ > 0）に従うとき，(X - m)/σ が集合 s に入る確率は，標準正規分布に従う Z が
s に入る確率に等しい。 -/
theorem gaussianReal_real_preimage_standardize (m : ℝ) {σ : ℝ} (hσ : 0 < σ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (gaussianReal m (σ ^ 2).toNNReal).real ((fun x ↦ (x - m) / σ) ⁻¹' s) =
      (gaussianReal 0 1).real s := by
  have hv : (σ ^ 2).toNNReal / .mk (σ ^ 2) (sq_nonneg σ) = 1 := by
    rw [Real.toNNReal_of_nonneg (sq_nonneg σ)]
    exact div_self fun h ↦ (pow_pos hσ 2).ne' (congrArg NNReal.toReal h)
  have hmap : (gaussianReal m (σ ^ 2).toNNReal).map (fun x ↦ (x - m) / σ) = gaussianReal 0 1 := by
    rw [show (fun x ↦ (x - m) / σ) = (· / σ) ∘ (· - m) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
      gaussianReal_map_div_const, sub_self, zero_div, hv]
  rw [← hmap, map_measureReal_apply (by fun_prop) hs]

/-- 標準正規分布の対称性：-Z が集合 s に入る確率は，Z が s に入る確率に等しい。 -/
theorem gaussianReal_real_preimage_neg {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussianReal 0 1).real ((fun z ↦ -z) ⁻¹' s) = (gaussianReal 0 1).real s := by
  rw [← map_measureReal_apply (by fun_prop) hs, gaussianReal_map_neg, neg_zero]

/-- 標準正規分布の対称性：P(-u ≦ Z ≦ 0) = p(u)。 -/
theorem gaussianReal_real_Icc_neg_zero (u : ℝ) :
    (gaussianReal 0 1).real (Set.Icc (-u) 0) = (gaussianReal 0 1).real (Set.Icc 0 u) := by
  rw [← gaussianReal_real_preimage_neg measurableSet_Icc]
  congr 1
  ext z
  simp [and_comm]

/-- 標準正規分布の対称性：P(Z ≦ 0) = 1/2。 -/
theorem gaussianReal_real_Iic_zero : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hneg : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Iic 0) := by
    rw [← gaussianReal_real_preimage_neg measurableSet_Iic]
    congr 1
    ext z
    simp
  have h := probReal_add_probReal_compl (μ := gaussianReal 0 1)
    (measurableSet_Ici (a := (0 : ℝ)))
  rw [Set.compl_Ici, measureReal_congr Iio_ae_eq_Iic, hneg] at h
  linarith

/-- 正規分布表の使い方：u，v ≧ 0 のとき P(-u ≦ Z ≦ v) = p(u) + p(v)。 -/
theorem gaussianReal_real_Icc_neg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (gaussianReal 0 1).real (Set.Icc (-u) v) =
      (gaussianReal 0 1).real (Set.Icc 0 u) + (gaussianReal 0 1).real (Set.Icc 0 v) := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hU : Set.Icc (-u) 0 ∪ Set.Icc 0 v = Set.Icc (-u) v :=
    Set.Icc_union_Icc_eq_Icc (by linarith) hv
  have hI : Set.Icc (-u) 0 ∩ Set.Icc 0 v = {0} :=
    Set.Icc_inter_Icc_eq_singleton (by linarith) hv
  have h := measureReal_union_add_inter (μ := gaussianReal 0 1) (s := Set.Icc (-u) 0)
    (measurableSet_Icc (a := (0 : ℝ)) (b := v))
  rwa [hU, hI, measureReal_def _ {0}, measure_singleton, ENNReal.toReal_zero, add_zero,
    gaussianReal_real_Icc_neg_zero] at h

/-- 正規分布表の使い方：u ≧ 0 のとき P(Z ≧ u) = 1/2 - p(u)。 -/
theorem gaussianReal_real_Ici {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Set.Ici u) = 1 / 2 - (gaussianReal 0 1).real (Set.Icc 0 u) := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  -- 全確率 1 を Z ≦ 0，0 < Z ≦ u，Z > u に分ける。
  have h := probReal_add_probReal_compl (μ := gaussianReal 0 1) (measurableSet_Iic (a := u))
  rw [Set.compl_Iic, measureReal_congr Ioi_ae_eq_Ici, ← Set.Iic_union_Ioc_eq_Iic hu,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    measureReal_congr Ioc_ae_eq_Icc, gaussianReal_real_Iic_zero] at h
  linarith

/-- 正規分布表の使い方：u ≧ 0 のとき P(Z ≦ -u) = 1/2 - p(u)。 -/
theorem gaussianReal_real_Iic_neg {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Set.Iic (-u)) = 1 / 2 - (gaussianReal 0 1).real (Set.Icc 0 u) := by
  rw [← gaussianReal_real_Ici hu, ← gaussianReal_real_preimage_neg measurableSet_Ici]
  congr 1
  ext z
  simp

/-! ### 正規分布表の値 -/

/-- 正規分布表の値：u ≧ 0 のとき p(u) = (1/√(2π)) ∫₀ᵘ e^(-x²/2) dx（確率は確率密度関数の定積分）。 -/
theorem gaussianReal_real_Icc_zero {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Set.Icc 0 u) =
      (√(2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2 / 2)) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
      (integral_nonneg fun x ↦ gaussianPDFReal_nonneg _ _ _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp [gaussianPDFReal, neg_div]

/-- e⁻ᵗ のべき級数の打ち切り：t ≧ 0 のとき，Σ (-t)ᵏ/k! を n 項で打ち切った和は，n が偶数なら e⁻ᵗ 以下，
奇数なら e⁻ᵗ 以上。n についての帰納法で，差を微分して増減を調べて示す。 -/
private theorem exp_neg_sub_sum_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (-1) ^ n * (Real.exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / k.factorial) := by
  induction n generalizing t with
  | zero => simpa using (Real.exp_pos _).le
  | succ n ih =>
    -- n + 1 項で打ち切ったときの差を微分すると，n 項で打ち切ったときの差になる。
    have hd (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (-1) ^ (n + 1) *
        (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-t) ^ k / k.factorial))
        ((-1) ^ n * (Real.exp (-x) - ∑ k ∈ Finset.range n, (-x) ^ k / k.factorial)) x := by
      have hs : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-t) ^ k / k.factorial)
          (-∑ k ∈ Finset.range n, (-x) ^ k / k.factorial) x := by
        simp_rw [Finset.sum_range_succ' _ n, ← Finset.sum_neg_distrib]
        simp only [pow_zero]
        refine (HasDerivAt.fun_sum fun k _ ↦ ?_).add_const _
        convert ((hasDerivAt_neg x).fun_pow (k + 1)).div_const ((k + 1).factorial : ℝ) using 1
        have : (k.factorial : ℝ) ≠ 0 := by positivity
        have : (k + 1 : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      convert (((hasDerivAt_neg x).exp).sub hs).const_mul ((-1 : ℝ) ^ (n + 1)) using 1
      ring
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact ih (le_of_lt hx))
    -- t = 0 での差は 0。
    refine le_of_eq_of_le ?_ (hm Set.self_mem_Ici ht ht)
    simp [Finset.sum_range_succ']

/-- e^(-x²/2) のべき級数を n 項で打ち切った和の項別積分。 -/
private theorem integral_sum_neg_sq_div_two_pow (n : ℕ) (u : ℝ) :
    ∫ x in (0 : ℝ)..u, ∑ k ∈ Finset.range n, (-(x ^ 2 / 2)) ^ k / k.factorial =
      ∑ k ∈ Finset.range n, (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)) := by
  rw [intervalIntegral.integral_finsetSum
    fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h (x : ℝ) : (-(x ^ 2 / 2)) ^ k / k.factorial =
      (-1 / 2) ^ k / k.factorial * x ^ (2 * k) := by
    rw [pow_mul, div_mul_eq_mul_div, ← mul_pow]
    ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

/-- 正規分布表の値の評価：u ≧ 0 のとき，p(u) = P(0 ≦ Z ≦ u) は，e^(-x²/2) のべき級数を 2N 項，2N + 1 項で
打ち切って項別積分し，√(2π) で割った値の間にある。 -/
theorem gaussianReal_real_Icc_zero_bounds (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (√(2 * Real.pi))⁻¹ * ∑ k ∈ Finset.range (2 * N),
        (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)) ≤
      (gaussianReal 0 1).real (Set.Icc 0 u) ∧
    (gaussianReal 0 1).real (Set.Icc 0 u) ≤
      (√(2 * Real.pi))⁻¹ * ∑ k ∈ Finset.range (2 * N + 1),
        (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)) := by
  rw [gaussianReal_real_Icc_zero hu, ← integral_sum_neg_sq_div_two_pow,
    ← integral_sum_neg_sq_div_two_pow]
  constructor <;> gcongr <;>
    refine intervalIntegral.integral_mono_on hu
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ ?_
  · have h := exp_neg_sub_sum_nonneg (2 * N) (by positivity : 0 ≤ x ^ 2 / 2)
    rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
    linarith
  · have h := exp_neg_sub_sum_nonneg (2 * N + 1) (by positivity : 0 ≤ x ^ 2 / 2)
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h
    linarith

/-- 正規分布表の値の数値評価：u ≧ 0 のとき，p(u) = P(0 ≦ Z ≦ u) が a と b の間にあることを，べき級数を
2N 項，2N + 1 項で打ち切った和と 2.506628 < √(2π) < 2.506629 で確かめる形。
`gaussianReal_real_Icc_zero_bounds` で √(2π) を小数ではさんだもの（u，a，b が小数・分数なら，仮定は有理数の
計算で確かめられる）。 -/
theorem gaussianReal_real_Icc_zero_mem_Ioo (N : ℕ) {u a b : ℝ} (hu : 0 ≤ u)
    (ha : a * 2.506629 < ∑ k ∈ Finset.range (2 * N),
      (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)))
    (hb : ∑ k ∈ Finset.range (2 * N + 1),
      (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)) < b * 2.506628) :
    (gaussianReal 0 1).real (Set.Icc 0 u) ∈ Set.Ioo a b := by
  obtain ⟨h₁, h₂⟩ := gaussianReal_real_Icc_zero_bounds N hu
  have hl : 2.506628 < √(2 * Real.pi) := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d6])
  have hr : √(2 * Real.pi) < 2.506629 :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith [Real.pi_lt_d6])
  have hs : 0 < √(2 * Real.pi) := by positivity
  rw [inv_mul_le_iff₀ hs] at h₁
  rw [le_inv_mul_iff₀ hs] at h₂
  have hp : 0 ≤ (gaussianReal 0 1).real (Set.Icc 0 u) := measureReal_nonneg
  -- a · 2.506629 < √(2π) p(u) ≦ 2.506629 p(u)，2.506628 p(u) ≦ √(2π) p(u) < b · 2.506628
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hr.le hp]
  · nlinarith [mul_le_mul_of_nonneg_right hl.le hp]

end NyushiMath
