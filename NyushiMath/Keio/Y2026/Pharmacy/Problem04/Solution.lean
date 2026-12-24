module

public import Mathlib
import NyushiMath.Lib.NormalDistribution

/-!
# 慶應義塾大学 2026年度入試 薬学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2026/Pharmacy/Problem04/README.md)

「得点の分布は正規分布であるとみなして良い」に従い，得点の分布を正規分布 N(220, 60²) そのもので表す。
無作為に選んだ 100 名の得点は，互いに独立にこの分布に従うとみなして `ω : Fin 100 → ℝ` で表す。

得点は整数なので，(ネ) は，連続な分布 N(220, 60²) で条件を満たす実数 K を整数に四捨五入した値とする。

(ヌ)(ヒ) の答えが 2 つずつあるのは，標準化した値の端点（5/6，4/3）をそのまま使うか，正規分布表を引くために
小数第 2 位までに丸めるかの違いによる。前者の答えを `part1`，`part3` に，後者の答えを `part1_table`，
`part3_table` に置く。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2026.Pharmacy.Problem04

open MeasureTheory ProbabilityTheory

/-- 得点の分布：平均値 220，標準偏差 60 の正規分布。 -/
noncomputable def score : Measure ℝ := gaussianReal 220 (60 ^ 2)

/-- 全受験生から無作為に選んだ 100 名の得点の分布：各人の得点は独立に `score` に従う。 -/
noncomputable def sample : Measure (Fin 100 → ℝ) := Measure.pi fun _ ↦ score

/-- 選んだ 100 名の得点の平均値 X̄。 -/
noncomputable def mean (ω : Fin 100 → ℝ) : ℝ := (∑ i, ω i) / 100

/-- x の小数第 n + 1 位を四捨五入して小数第 n 位まで求めた値。 -/
noncomputable def roundTo (n : ℕ) (x : ℝ) : ℝ := round (x * 10 ^ n) / 10 ^ n

/-- 正規分布表の z₀ = z の値：標準正規分布の密度曲線と z 軸で囲まれる部分のうち，0 から z までの部分の
面積（小数第 5 位まで）。 -/
noncomputable def table (z : ℝ) : ℝ := roundTo 5 ((gaussianReal 0 1).real (Set.Icc 0 z))

/-- (2) の条件：得点が K 点以上である受験生の人数（受験者数 2500 と割合の積）が 50 名である。 -/
def IsThreshold (K : ℝ) : Prop := 2500 * score.real (Set.Ici K) = 50

/-! ### 正規分布表の値

正規分布表の値は，密度関数 e^(-x²/2)/√(2π) のべき級数を項別積分して評価する。 -/

/-- u ≧ 0 のとき，0 ≦ Z ≦ u となる確率は確率密度関数の定積分で表される。 -/
theorem gaussian_Icc {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Set.Icc 0 u) =
      (√(2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2 / 2)) := by
  rw [measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
      (integral_nonneg fun x ↦ gaussianPDFReal_nonneg _ _ _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp [gaussianPDFReal, neg_div]

/-- e⁻ᵗ を与えるべき級数を n 項で打ち切った和は，t ≧ 0 で n が奇数なら e⁻ᵗ 以上，偶数なら e⁻ᵗ 以下。 -/
theorem exp_neg_alternating (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (-1) ^ n * (Real.exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / k.factorial) := by
  induction n generalizing t with
  | zero => simpa using (Real.exp_pos _).le
  | succ n ih =>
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
    refine le_of_eq_of_le ?_ (hm Set.self_mem_Ici ht ht)
    simp [Finset.sum_range_succ']

/-- 上の和で t = x²/2 としたものの項別積分。 -/
theorem integral_partial_sum (n : ℕ) (u : ℝ) :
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

/-- 0 ≦ x ≦ u での e^(-x²/2) の定積分は，べき級数を 26 項，27 項で打ち切って項別積分した値の間にある。 -/
theorem integral_exp_bounds {u : ℝ} (hu : 0 ≤ u) :
    ∑ k ∈ Finset.range 26, (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)) ≤
        ∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2 / 2)) ∧
      ∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2 / 2)) ≤
        ∑ k ∈ Finset.range 27, (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)) := by
  constructor <;> rw [← integral_partial_sum] <;>
    refine intervalIntegral.integral_mono_on hu
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ ?_
  · linarith [exp_neg_alternating 26 (by positivity : 0 ≤ x ^ 2 / 2)]
  · linarith [exp_neg_alternating 27 (by positivity : 0 ≤ x ^ 2 / 2)]

/-- 2.506628 < √(2π) < 2.506629。 -/
theorem sqrt_two_pi_bounds : 2.506628 < √(2 * Real.pi) ∧ √(2 * Real.pi) < 2.506629 :=
  ⟨Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d6]),
    (Real.sqrt_lt' (by norm_num)).2 (by linarith [Real.pi_lt_d6])⟩

/-- e^(-x²/2) の定積分を a，b ではさむと，P(0 ≦ Z ≦ u) は a/2.506629 と b/2.506628 の間にある。 -/
theorem gaussian_Icc_bounds {u a b : ℝ} (hu : 0 ≤ u) (h0 : 0 < a)
    (ha : a ≤ ∑ k ∈ Finset.range 26,
      (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)))
    (hb : ∑ k ∈ Finset.range 27,
      (-1 / 2) ^ k / k.factorial * (u ^ (2 * k + 1) / (2 * k + 1)) ≤ b) :
    a / 2.506629 < (gaussianReal 0 1).real (Set.Icc 0 u) ∧
      (gaussianReal 0 1).real (Set.Icc 0 u) < b / 2.506628 := by
  obtain ⟨h1, h2⟩ := integral_exp_bounds hu
  obtain ⟨h3, h4⟩ := sqrt_two_pi_bounds
  have hs : 0 < √(2 * Real.pi) := by positivity
  rw [gaussian_Icc hu, inv_mul_eq_div]
  constructor
  · exact (div_lt_div_of_pos_left h0 hs h4).trans_le (by gcongr; linarith)
  · refine lt_of_le_of_lt (b := b / √(2 * Real.pi)) (by gcongr; linarith) ?_
    exact div_lt_div_of_pos_left (by linarith) (by norm_num) h3

/-- 正規分布表の z₀ = 0.50 の値：P(0 ≦ Z ≦ 0.5) = 0.19146…。 -/
theorem gaussian_half : 0.191462 < (gaussianReal 0 1).real (Set.Icc 0 (1 / 2)) ∧
    (gaussianReal 0 1).real (Set.Icc 0 (1 / 2)) < 0.191464 := by
  have h := gaussian_Icc_bounds (u := 1 / 2) (a := 0.4799252) (b := 0.4799253) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨lt_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

/-- 正規分布表の z₀ = 0.83 の値：P(0 ≦ Z ≦ 0.83) = 0.29673…。 -/
theorem gaussian_083 : 0.296730 < (gaussianReal 0 1).real (Set.Icc 0 (0.83)) ∧
    (gaussianReal 0 1).real (Set.Icc 0 (0.83)) < 0.296732 := by
  have h := gaussian_Icc_bounds (u := 0.83) (a := 0.7437933) (b := 0.7437934) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨lt_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

/-- P(0 ≦ Z ≦ 5/6) = 0.29767…（正規分布表の z₀ = 0.83，0.84 の値の間）。 -/
theorem gaussian_five_sixths : 0.297671 < (gaussianReal 0 1).real (Set.Icc 0 (5 / 6)) ∧
    (gaussianReal 0 1).real (Set.Icc 0 (5 / 6)) < 0.297673 := by
  have h := gaussian_Icc_bounds (u := 5 / 6) (a := 0.7461520) (b := 0.7461521) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨lt_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

/-- 正規分布表の z₀ = 1.33 の値：P(0 ≦ Z ≦ 1.33) = 0.40824…。 -/
theorem gaussian_133 : 0.408240 < (gaussianReal 0 1).real (Set.Icc 0 (1.33)) ∧
    (gaussianReal 0 1).real (Set.Icc 0 (1.33)) < 0.408242 := by
  have h := gaussian_Icc_bounds (u := 1.33) (a := 1.0233080) (b := 1.0233081) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨lt_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

/-- P(0 ≦ Z ≦ 4/3) = 0.40878…（正規分布表の z₀ = 1.33，1.34 の値の間）。 -/
theorem gaussian_four_thirds : 0.408788 < (gaussianReal 0 1).real (Set.Icc 0 (4 / 3)) ∧
    (gaussianReal 0 1).real (Set.Icc 0 (4 / 3)) < 0.408790 := by
  have h := gaussian_Icc_bounds (u := 4 / 3) (a := 1.0246815) (b := 1.0246816) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨lt_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

/-- 正規分布表の z₀ = 2.00 の値：P(0 ≦ Z ≦ 2) = 0.47724…（四捨五入して 0.47725）。 -/
theorem gaussian_two : 0.477249 < (gaussianReal 0 1).real (Set.Icc 0 (2)) ∧
    (gaussianReal 0 1).real (Set.Icc 0 (2)) < 0.477251 := by
  have h := gaussian_Icc_bounds (u := 2) (a := 1.1962880) (b := 1.1962881) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact ⟨lt_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩

/-- 342.5 点を標準化した値 49/24（約 2.04）では P(0 ≦ Z ≦ 49/24) < 0.48。 -/
theorem gaussian_lt_048 : (gaussianReal 0 1).real (Set.Icc 0 (49 / 24)) < 0.48 := by
  have h := gaussian_Icc_bounds (u := 49 / 24) (a := 1.201) (b := 1.202) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact h.2.trans (by norm_num)

/-- 343.5 点を標準化した値 247/120（約 2.06）では P(0 ≦ Z ≦ 247/120) > 0.48。 -/
theorem gaussian_gt_048 : 0.48 < (gaussianReal 0 1).real (Set.Icc 0 (247 / 120)) := by
  have h := gaussian_Icc_bounds (u := 247 / 120) (a := 1.2035) (b := 1.2045) (by norm_num)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact lt_trans (by norm_num) h.1

/-! ### 四捨五入 -/

/-- 整数 m について m - 1/2 ≦ x < m + 1/2 なら，x を四捨五入した値は m。 -/
theorem round_eq_of_bounds {x : ℝ} {m : ℤ} (h1 : m - 1 / 2 ≤ x) (h2 : x < m + 1 / 2) :
    round x = m := by
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

/-- m/10ⁿ - 1/(2·10ⁿ) ≦ x < m/10ⁿ + 1/(2·10ⁿ) なら，x を小数第 n 位まで求めた値は m/10ⁿ。 -/
theorem roundTo_eq {n : ℕ} {x : ℝ} (m : ℤ) (h1 : (m - 1 / 2) / 10 ^ n ≤ x)
    (h2 : x < (m + 1 / 2) / 10 ^ n) : roundTo n x = m / 10 ^ n := by
  rw [roundTo, round_eq_of_bounds ((div_le_iff₀ (by positivity)).1 h1)
    ((lt_div_iff₀ (by positivity)).1 h2)]

/-! ### 標準化 -/

/-- 標準化：得点 X に対し Z = (X - 220)/60 は標準正規分布に従う。 -/
theorem score_standardize {s : Set ℝ} (hs : MeasurableSet s) :
    score.real ((fun x ↦ (x - 220) / 60) ⁻¹' s) = (gaussianReal 0 1).real s := by
  have h := NyushiMath.gaussianReal_real_preimage_standardize 220 (σ := 60) (by norm_num) hs
  rwa [show ((60 : ℝ) ^ 2).toNNReal = 60 ^ 2 by norm_num [Real.toNNReal_pow]] at h

/-- 0 ≦ u ≦ v のとき P(u ≦ Z ≦ v) = P(0 ≦ Z ≦ v) - P(0 ≦ Z ≦ u)。 -/
theorem gaussian_Icc_sub {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (gaussianReal 0 1).real (Set.Icc u v) =
      (gaussianReal 0 1).real (Set.Icc 0 v) - (gaussianReal 0 1).real (Set.Icc 0 u) := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [← measureReal_congr (μ := gaussianReal 0 1) (Ioc_ae_eq_Icc (a := u) (b := v)),
    ← Set.Icc_union_Ioc_eq_Icc hu huv, measureReal_union
      (Set.disjoint_left.2 fun x h1 h2 ↦ (h1.2.trans_lt h2.1).false) measurableSet_Ioc]
  ring

/-- 250 ≦ X ≦ 270 は 1/2 ≦ Z ≦ 5/6 と同じ。 -/
theorem score_middle : score.real (Set.Icc 250 270) =
    (gaussianReal 0 1).real (Set.Icc 0 (5 / 6)) - (gaussianReal 0 1).real (Set.Icc 0 (1 / 2)) := by
  rw [← gaussian_Icc_sub (by norm_num) (by norm_num), ← score_standardize measurableSet_Icc]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- X ≧ K は Z ≧ (K - 220)/60 と同じ。 -/
theorem score_Ici (K : ℝ) :
    score.real (Set.Ici K) = (gaussianReal 0 1).real (Set.Ici ((K - 220) / 60)) := by
  rw [← score_standardize measurableSet_Ici]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici]
  constructor <;> intro h <;> linarith

/-- 条件は P(Z ≧ (K - 220)/60) = 50/2500 = 0.02 と同じ。 -/
theorem isThreshold_iff (K : ℝ) :
    IsThreshold K ↔ (gaussianReal 0 1).real (Set.Ici ((K - 220) / 60)) = 0.02 := by
  rw [IsThreshold, score_Ici]
  constructor <;> intro h <;> linarith

/-- 0.5 - 0.02 = 0.48 なので，P(Z ≧ 49/24) > 0.02。 -/
theorem gaussian_Ici_gt : 0.02 < (gaussianReal 0 1).real (Set.Ici (49 / 24)) := by
  rw [NyushiMath.gaussianReal_real_Ici (by norm_num)]
  linarith [gaussian_lt_048]

/-- 0.5 - 0.02 = 0.48 なので，P(Z ≧ 247/120) < 0.02。 -/
theorem gaussian_Ici_lt : (gaussianReal 0 1).real (Set.Ici (247 / 120)) < 0.02 := by
  rw [NyushiMath.gaussianReal_real_Ici (by norm_num)]
  linarith [gaussian_gt_048]

/-- (2) の条件を満たす K が存在する。 -/
theorem exists_isThreshold : ∃ K, IsThreshold K := by
  -- P(Z ≧ z) は z ≧ 0 で連続で，z = 49/24 のとき 0.02 より大きく，z = 247/120 のとき 0.02 より小さい。
  have hcont : ContinuousOn (fun z ↦ (gaussianReal 0 1).real (Set.Ici z))
      (Set.Icc (49 / 24) (247 / 120)) := by
    refine ContinuousOn.congr (f := fun z ↦ 1 / 2 -
      (√(2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..z, Real.exp (-(x ^ 2 / 2)))
      (Continuous.continuousOn ?_) fun z hz ↦ ?_
    · have := intervalIntegral.continuous_primitive (μ := volume)
        (f := fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)))
        (fun a b ↦ Continuous.intervalIntegrable (by fun_prop) a b) 0
      fun_prop
    · have hz0 : 0 ≤ z := le_trans (by norm_num) hz.1
      exact (NyushiMath.gaussianReal_real_Ici hz0).trans (by rw [gaussian_Icc hz0])
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc' (by norm_num) hcont
    ⟨gaussian_Ici_lt.le, gaussian_Ici_gt.le⟩
  refine ⟨220 + 60 * z, (isThreshold_iff _).2 ?_⟩
  rwa [show (220 + 60 * z - 220) / 60 = z by ring]

/-- (2) の条件を満たす K は 342.5 < K < 343.5 を満たす。 -/
theorem IsThreshold.bounds {K : ℝ} (hK : IsThreshold K) : 342.5 < K ∧ K < 343.5 := by
  rw [isThreshold_iff] at hK
  constructor <;> by_contra! h
  · have := measureReal_mono (μ := gaussianReal 0 1) (Set.Ici_subset_Ici.2
      (show (K - 220) / 60 ≤ 49 / 24 by linarith))
    linarith [gaussian_Ici_gt]
  · have := measureReal_mono (μ := gaussianReal 0 1) (Set.Ici_subset_Ici.2
      (show 247 / 120 ≤ (K - 220) / 60 by linarith))
    linarith [gaussian_Ici_lt]

/-! ### 標本平均の分布 -/

/-- 得点の分布は確率分布である。 -/
instance : IsProbabilityMeasure score := by
  unfold score
  infer_instance

/-- 選んだ 100 名の得点の分布は確率分布である。 -/
instance : IsProbabilityMeasure sample := by
  unfold sample
  infer_instance

/-- i 番目に選んだ受験生の得点は `score` に従う。 -/
theorem sample_map_eval (i : Fin 100) : sample.map (fun ω ↦ ω i) = score :=
  (measurePreserving_eval (fun _ : Fin 100 ↦ score) i).map_eq

/-- X̄ の期待値：E(X̄) = 100·220/100 = 220。 -/
theorem integral_mean : ∫ ω, mean ω ∂sample = 220 := by
  have hi (i : Fin 100) : ∫ ω, ω i ∂sample = 220 := by
    rw [← integral_map (φ := fun ω : Fin 100 → ℝ ↦ ω i) (f := fun x ↦ x)
      (measurable_pi_apply i).aemeasurable (by fun_prop), sample_map_eval, score,
      integral_id_gaussianReal]
  have hint (i : Fin 100) : Integrable (fun ω ↦ ω i) sample :=
    Integrable.comp_aemeasurable (g := fun x : ℝ ↦ x) (by
      rw [sample_map_eval, score]
      exact (memLp_id_gaussianReal 1).integrable le_rfl) (measurable_pi_apply i).aemeasurable
  simp only [mean]
  rw [integral_div, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [hi]
  norm_num

/-- X̄ の分散：各人の得点は独立なので V(X̄) = 100·60²/100² = 36。 -/
theorem variance_mean : Var[mean; sample] = 36 := by
  have h := variance_sum_pi (μ := fun _ : Fin 100 ↦ score) (X := fun _ x ↦ x)
    fun _ ↦ memLp_id_gaussianReal 2
  have hm : mean = fun ω ↦ (1 / 100) * (∑ i, fun ω : Fin 100 → ℝ ↦ ω i) ω := by
    ext ω
    rw [mean, Finset.sum_apply]
    ring
  rw [hm, variance_const_mul, sample, h]
  simp only [score, variance_fun_id_gaussianReal]
  norm_num

/-- X̄ は独立な正規分布に従う確率変数の和の定数倍なので正規分布に従い，平均 220，分散 36 より
N(220, 36) に従う。 -/
theorem map_mean : sample.map mean = gaussianReal 220 36 := by
  have hind : iIndepFun (fun (i : Fin 100) (ω : Fin 100 → ℝ) ↦ ω i) sample :=
    iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ by fun_prop
  have hlaw (i : Fin 100) : HasGaussianLaw (fun ω : Fin 100 → ℝ ↦ ω i) sample :=
    ⟨(measurable_pi_apply i).aemeasurable, by
      rw [sample_map_eval, score]
      infer_instance⟩
  have hmean : HasGaussianLaw mean sample := by
    have h := (iIndepFun.hasGaussianLaw_fun_sum hlaw hind).fun_smul (1 / 100 : ℝ)
    have hm : mean = fun ω ↦ (1 / 100 : ℝ) • ∑ i, ω i := by
      ext ω
      rw [mean, smul_eq_mul]
      ring
    rwa [hm]
  rw [hmean.map_eq_gaussianReal, integral_mean, variance_mean]
  norm_num

/-- 標準化：212 ≦ X̄ ≦ 232 は -4/3 ≦ (X̄ - 220)/6 ≦ 2 と同じなので，その確率は
P(0 ≦ Z ≦ 4/3) + P(0 ≦ Z ≦ 2)。 -/
theorem mean_middle (h : sample.map mean = gaussianReal 220 36) :
    sample.real {ω | mean ω ∈ Set.Icc 212 232} =
      (gaussianReal 0 1).real (Set.Icc 0 (4 / 3)) + (gaussianReal 0 1).real (Set.Icc 0 2) := by
  have hm : Measurable mean := by
    unfold mean
    fun_prop
  have hst := NyushiMath.gaussianReal_real_preimage_standardize 220 (σ := 6) (by norm_num)
    (measurableSet_Icc (a := -(4 / 3 : ℝ)) (b := 2))
  rw [show ((6 : ℝ) ^ 2).toNNReal = 36 by norm_num] at hst
  rw [← NyushiMath.gaussianReal_real_Icc_neg (by norm_num) (by norm_num), ← hst, ← h,
    map_measureReal_apply hm (measurableSet_Icc.preimage (by fun_prop))]
  refine congrArg sample.real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- (3) (ヒ) の値：P(0 ≦ Z ≦ 4/3) + P(0 ≦ Z ≦ 2) を小数第 5 位まで求めると 0.88604。 -/
theorem roundTo_mean_middle (h : sample.map mean = gaussianReal 220 36) :
    roundTo 5 (sample.real {ω | mean ω ∈ Set.Icc 212 232}) = 0.88604 := by
  obtain ⟨h1, h2⟩ := gaussian_four_thirds
  obtain ⟨h3, h4⟩ := gaussian_two
  rw [mean_middle h, roundTo_eq 88604 (by norm_num; linarith) (by norm_num; linarith)]
  norm_num

/-- √36 = 6。 -/
theorem sqrt_36 : √(36 : ℝ) = 6 := by
  rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### 主定理 -/

/-- (1) (ヌ) 得点が 250 点以上 270 点以下である受験生の割合は，小数第 5 位まで求めると 0.10621。 -/
theorem part1 : roundTo 5 (score.real (Set.Icc 250 270)) = 0.10621 := by
  obtain ⟨h1, h2⟩ := gaussian_five_sixths
  obtain ⟨h3, h4⟩ := gaussian_half
  rw [score_middle, roundTo_eq 10621 (by norm_num; linarith) (by norm_num; linarith)]
  norm_num

/-- (1) (ヌ) のもう 1 つの答え：250 点，270 点を標準化した値を小数第 2 位までに丸めて正規分布表を引くと，
割合は 0.10527。 -/
theorem part1_table :
    table (roundTo 2 ((270 - 220) / 60)) - table (roundTo 2 ((250 - 220) / 60)) = 0.10527 := by
  obtain ⟨h1, h2⟩ := gaussian_083
  obtain ⟨h3, h4⟩ := gaussian_half
  have e1 : roundTo 2 ((270 - 220) / 60) = 0.83 := by
    rw [roundTo_eq 83 (by norm_num) (by norm_num)]
    norm_num
  have e2 : roundTo 2 ((250 - 220) / 60) = 1 / 2 := by
    rw [roundTo_eq 50 (by norm_num) (by norm_num)]
    norm_num
  rw [e1, e2, table, table, roundTo_eq 29673 (by norm_num; linarith) (by norm_num; linarith),
    roundTo_eq 19146 (by norm_num; linarith) (by norm_num; linarith)]
  norm_num

/-- (2) (ネ) 得点が K 点以上である受験生が 50 名であるとき，K の値は整数で求めると 343。 -/
theorem part2 {K : ℝ} (hK : IsThreshold K) : round K = 343 := by
  obtain ⟨h1, h2⟩ := hK.bounds
  exact round_eq_of_bounds (by norm_num; linarith) (by norm_num; linarith)

/-- (3) X̄ は正規分布 N(220, 36) に従い（(ノ) 220，(ハ) 36），(ヒ) X̄ が 212 点以上 232 点以下となる確率は，
小数第 5 位まで求めると 0.88604。 -/
theorem part3 :
    sample.map mean = gaussianReal 220 36 ∧
      roundTo 5 (sample.real {ω | mean ω ∈ Set.Icc 212 232}) = 0.88604 := by
  exact ⟨map_mean, roundTo_mean_middle map_mean⟩

/-- (3) (ヒ) のもう 1 つの答え：212 点，232 点を標準偏差 √36（(ハ) の値を代入）で標準化した値を小数第 2 位
までに丸めて正規分布表を引くと，確率は 0.88549（平均より下の部分の面積は，対称性により上側の面積として
引く）。 -/
theorem part3_table :
    table (roundTo 2 ((220 - 212) / √36)) + table (roundTo 2 ((232 - 220) / √36)) = 0.88549 := by
  obtain ⟨h1, h2⟩ := gaussian_133
  obtain ⟨h3, h4⟩ := gaussian_two
  have e1 : roundTo 2 ((220 - 212) / 6) = 1.33 := by
    rw [roundTo_eq 133 (by norm_num) (by norm_num)]
    norm_num
  have e2 : roundTo 2 ((232 - 220) / 6) = 2 := by
    rw [roundTo_eq 200 (by norm_num) (by norm_num)]
    norm_num
  rw [sqrt_36, e1, e2, table, table,
    roundTo_eq 40824 (by norm_num; linarith) (by norm_num; linarith),
    roundTo_eq 47725 (by norm_num; linarith) (by norm_num; linarith)]
  norm_num

/-! ### (3) の別解（特性関数）

X̄ の特性関数 E(e^(itX̄)) を，独立な各人の得点の特性関数の積として直接計算し，N(220, 36) の特性関数と
一致することを示す。 -/

namespace Alt.CharFun

/-- 得点の和 T の特性関数は，得点の特性関数の 100 乗：E(e^(itT)) = (e^(220it - 60²t²/2))¹⁰⁰。 -/
theorem charFun_sum (t : ℝ) :
    charFun (sample.map fun ω ↦ ∑ i, ω i) t =
      Complex.exp (t * 220 * Complex.I - 60 ^ 2 * t ^ 2 / 2) ^ 100 := by
  rw [sample, charFun_map_sum_pi_eq_prod]
  simp [score, charFun_gaussianReal]

/-- X̄ = T/100 の特性関数は T の特性関数の t/100 での値で，N(220, 36) の特性関数に等しい。 -/
theorem map_mean : sample.map mean = gaussianReal 220 36 := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hm : mean = (fun x ↦ (1 / 100) * x) ∘ fun ω ↦ ∑ i, ω i := by
    ext ω
    rw [mean, Function.comp_apply]
    ring
  rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_mul, charFun_sum,
    ← Complex.exp_natCast_mul, charFun_gaussianReal]
  congr 1
  push_cast
  ring

/-- (3) 別解（特性関数）：X̄ は正規分布 N(220, 36) に従い（(ノ) 220，(ハ) 36），(ヒ) X̄ が 212 点以上
232 点以下となる確率は，小数第 5 位まで求めると 0.88604。 -/
theorem part3 :
    sample.map mean = gaussianReal 220 36 ∧
      roundTo 5 (sample.real {ω | mean ω ∈ Set.Icc 212 232}) = 0.88604 := by
  exact ⟨map_mean, roundTo_mean_middle map_mean⟩

end Alt.CharFun

end NyushiMath.Keio.Y2026.Pharmacy.Problem04
