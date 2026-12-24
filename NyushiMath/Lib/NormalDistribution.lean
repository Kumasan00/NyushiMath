module

public import Mathlib

/-!
# 正規分布

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 標準化：X が正規分布 N(m, σ²) に従うとき，Z = (X - m)/σ は標準正規分布 N(0, 1) に従う。
- 標準正規分布の対称性（正規分布表の使い方）：p(u) = P(0 ≦ Z ≦ u) とおくと，P(Z ≦ 0) = 1/2，
  P(-u ≦ Z ≦ v) = p(u) + p(v)，P(Z ≦ -u) = P(Z ≧ u) = 1/2 - p(u)（u，v ≧ 0）。

確率変数の確率は，その分布（Mathlib の `gaussianReal m v`。v は分散）で表し，正規分布表の値 p(u) は
`(gaussianReal 0 1).real (Set.Icc 0 u)` と書く。Mathlib には分布の変換（`gaussianReal_map_neg`・
`gaussianReal_map_sub_const`・`gaussianReal_map_div_const` など）がある。ここには，それを確率の形に
したものを置く。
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

end NyushiMath
