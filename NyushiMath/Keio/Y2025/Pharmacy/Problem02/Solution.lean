module

public import Mathlib
import NyushiMath.Lib.NormalDistribution

/-!
# 慶應義塾大学 2025年度入試 薬学部 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Pharmacy/Problem02/README.md)

1000 人に薬 β を投与した結果を `ω : Fin 1000 → Bool` で表す（`ω i` は i 番目の患者に効果が認められたか）。

(2) の答えは，問題文の「√3 = 1.7，√5 = 2.2 として計算し」に依存する。これらは等式としては偽なので仮定に
せず，根号の中を簡単にして分母を有理化した標準偏差 √0.00024 = 4√3√5/1000 に代入する値として，`part2` の
主張に書き込む。√ の真の値で計算すると最小の値は 426 になり，これを `part2_exact` に置く。正規分布表の値は
丸めた値なので主張に使わず，棄却域は標準正規分布の確率そのもので定める。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Pharmacy.Problem02

open MeasureTheory ProbabilityTheory

/-! ### 標本比率 -/

/-- 薬 α を投与された患者のうち，治療の効果が認められる割合 40%。 -/
noncomputable def rateα : ℝ := 40 / 100

/-- 帰無仮説 H₀：薬 β の母比率 p は薬 α の割合に等しい。 -/
def H₀ (p : ℝ) : Prop := p = rateα

/-- 対立仮説 H₁：薬 β の母比率 p は薬 α の割合より高い。 -/
def H₁ (p : ℝ) : Prop := rateα < p

/-- 母比率が p のときの，1000 人の結果 ω についての量 X の期待値：（値）×（その確率）の和。
各患者には独立に確率 p で効果が認められる。 -/
def expectation (p : ℝ) (X : (Fin 1000 → Bool) → ℝ) : ℝ :=
  ∑ ω, X ω * ∏ i, if ω i then p else 1 - p

/-- 標本比率 R：1000 人のうち効果が認められた人の割合。 -/
noncomputable def R (ω : Fin 1000 → Bool) : ℝ := Finset.card {i | ω i} / 1000

/-- 母比率が p のときの，R の分散：平均との差の 2 乗の期待値。 -/
noncomputable def varianceR (p : ℝ) : ℝ := expectation p fun ω ↦ (R ω - expectation p R) ^ 2

/-! ### 検定 -/

/-- 有意水準 5% の右側検定の棄却域は z ≧ c：Z が標準正規分布に従うとき P(Z ≧ c) = 0.05。 -/
def IsCritical (c : ℝ) : Prop := (gaussianReal 0 1).real (Set.Ici c) = 0.05

/-- u ≧ 0 のとき，0 ≦ Z ≦ u となる確率は確率密度関数の定積分で表され，P(Z ≧ u) は 0.5 からそれを
引いたもの。 -/
theorem gaussian_Ici {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real (Set.Ici u) =
      1 / 2 - (√(2 * Real.pi))⁻¹ * ∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2 / 2)) := by
  rw [NyushiMath.gaussianReal_real_Ici hu, NyushiMath.gaussianReal_real_Icc_zero hu]

/-- 正規分布表の z₀ = 1.64 の値 0.4495 は 0.45 より小さく，P(Z ≧ 1.64) > 0.05。 -/
theorem gaussian_Ici_gt : 0.05 < (gaussianReal 0 1).real (Set.Ici 1.64) := by
  have h := NyushiMath.gaussianReal_real_Icc_zero_mem_Ioo 5 (u := 1.64) (a := 0.449) (b := 0.45)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [NyushiMath.gaussianReal_real_Ici (by norm_num)]
  linarith [h.2]

/-- 正規分布表の z₀ = 1.65 の値 0.4505 は 0.45 より大きく，P(Z ≧ 1.65) < 0.05。 -/
theorem gaussian_Ici_lt : (gaussianReal 0 1).real (Set.Ici 1.65) < 0.05 := by
  have h := NyushiMath.gaussianReal_real_Icc_zero_mem_Ioo 5 (u := 1.65) (a := 0.45) (b := 0.451)
    (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [NyushiMath.gaussianReal_real_Ici (by norm_num)]
  linarith [h.1]

/-- 棄却域を定める c が存在する。 -/
theorem exists_isCritical : ∃ c, IsCritical c := by
  -- P(Z ≧ u) は u ≧ 0 で連続で，u = 1.64 のとき 0.05 より大きく，u = 1.65 のとき 0.05 より小さい。
  have hcont : ContinuousOn (fun u ↦ (gaussianReal 0 1).real (Set.Ici u)) (Set.Icc 1.64 1.65) := by
    refine ContinuousOn.congr (Continuous.continuousOn ?_)
      fun u hu ↦ gaussian_Ici (le_trans (by norm_num) hu.1)
    have := intervalIntegral.continuous_primitive (μ := volume)
      (f := fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)))
      (fun a b ↦ Continuous.intervalIntegrable (by fun_prop) a b) 0
    fun_prop
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' (by norm_num) hcont
    ⟨gaussian_Ici_lt.le, gaussian_Ici_gt.le⟩
  exact ⟨c, hc⟩

/-- 棄却域は z ≧ c（c は約 1.64）：正規分布表より，1.64 < c < 1.65。 -/
theorem IsCritical.bounds {c : ℝ} (hc : IsCritical c) : 1.64 < c ∧ c < 1.65 := by
  rw [IsCritical] at hc
  constructor
  · by_contra! h
    have := measureReal_mono (μ := gaussianReal 0 1) (Set.Ici_subset_Ici.2 h)
    linarith [gaussian_Ici_gt]
  · by_contra! h
    have := measureReal_mono (μ := gaussianReal 0 1) (Set.Ici_subset_Ici.2 h)
    linarith [gaussian_Ici_lt]

/-- R の標準偏差 √0.00024 = 4√3√5/1000（(テ)(ト) の値を代入）の，√3，√5 の値を s₃，s₅ として
計算した値。 -/
noncomputable def sd (s₃ s₅ : ℝ) : ℝ := 4 * s₃ * s₅ / 1000

/-- √3，√5 の真の値を使えば，`sd` は R の標準偏差 √0.00024 に等しい。 -/
theorem sd_sqrt : sd √3 √5 = √0.00024 := by
  have h₃ : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₅ : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by unfold sd; positivity)).2 ?_ |>.symm
  rw [sd, show 4 * √3 * √5 / 1000 * (4 * √3 * √5 / 1000) = 16 * √3 ^ 2 * √5 ^ 2 / 1000 ^ 2 by ring,
    h₃, h₅]
  norm_num

/-- R の標準偏差を σ として，k 人に効果が認められたときの R = k/1000 を標準化した値 (R - 0.4)/σ
（(テ) の値を代入）。 -/
noncomputable def zScore (σ : ℝ) (k : ℕ) : ℝ := (k / 1000 - 0.4) / σ

/-- (2) の対象：1000 人のうち n 人以上に効果が認められると H₀ が棄却され，薬 β の方が効果が認められる
割合が高いと判断される n の全体（R の標準偏差を σ とし，棄却域は z ≧ c）。 -/
def thresholds (σ c : ℝ) : Set ℕ := {n | ∀ k ∈ Set.Icc n 1000, zScore σ k ∈ Set.Ici c}

/-- 独立な n 回の試行で，効果が認められる人数は二項分布 B(n, p) に従う：人数の関数 f の期待値は
Σ f(k) ₙCₖ pᵏ(1 - p)ⁿ⁻ᵏ。 -/
theorem sum_binomial (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    ∑ ω : Fin n → Bool, f (Finset.card {i | ω i}) * ∏ i, (if ω i then p else 1 - p) =
      ∑ k ∈ Finset.range (n + 1), f k * (n.choose k * p ^ k * (1 - p) ^ (n - k)) := by
  -- ちょうど k 人の集合に効果が認められる確率は pᵏ(1 - p)ⁿ⁻ᵏ
  have hw (ω : Fin n → Bool) : ∏ i, (if ω i then p else 1 - p) =
      p ^ Finset.card {i | ω i} * (1 - p) ^ (n - Finset.card {i | ω i}) := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ ω i = true)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    omega
  simp_rw [hw]
  -- k 人の選び方は ₙCₖ 通り
  have h := Finset.sum_powerset_apply_card
    (fun k ↦ f k * (p ^ k * (1 - p) ^ (n - k))) (x := (Finset.univ : Finset (Fin n)))
  rw [Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
  calc _ = ∑ s : Finset (Fin n), f s.card * (p ^ s.card * (1 - p) ^ (n - s.card)) :=
        Finset.sum_nbij' (fun ω ↦ Finset.univ.filter fun i ↦ ω i) (fun s i ↦ decide (i ∈ s))
          (by simp) (by simp) (fun ω _ ↦ by ext; simp) (fun s _ ↦ by ext; simp) (fun _ _ ↦ rfl)
    _ = _ := by
        rw [h]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [nsmul_eq_mul]
        ring

/-- 二項分布 B(n, p) の平均は np。 -/
theorem binomial_mean (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (n.choose k * p ^ k * (1 - p) ^ (n - k)) = n * p := by
  simpa [bernsteinPolynomial, Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ n)

/-- 二項分布 B(n, p) の分散は np(1 - p)。 -/
theorem binomial_variance (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n * p - k) ^ 2 * (n.choose k * p ^ k * (1 - p) ^ (n - k)) =
      n * p * (1 - p) := by
  simpa [bernsteinPolynomial, Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ n)

/-- R の平均は 1000p/1000 = p。 -/
theorem expectation_R (p : ℝ) : expectation p R = p := by
  have h := sum_binomial 1000 p fun k ↦ k / 1000
  simp_rw [div_mul_eq_mul_div _ (1000 : ℝ), ← Finset.sum_div, binomial_mean] at h
  simp_rw [expectation, R, div_mul_eq_mul_div _ (1000 : ℝ), ← Finset.sum_div]
  rw [h]
  push_cast
  ring

/-- R の分散は 1000p(1 - p)/1000² = p(1 - p)/1000。 -/
theorem varianceR_eq (p : ℝ) : varianceR p = p * (1 - p) / 1000 := by
  have h := sum_binomial 1000 p fun k ↦ (k / 1000 - p) ^ 2
  have hk (k : ℕ) (a : ℝ) : ((k : ℝ) / 1000 - p) ^ 2 * a =
      (((1000 : ℕ) : ℝ) * p - k) ^ 2 * a / 1000 ^ 2 := by
    push_cast
    ring
  rw [varianceR, expectation_R, expectation]
  simp_rw [R]
  rw [h]
  simp_rw [hk, ← Finset.sum_div, binomial_variance]
  push_cast
  ring

/-- N 人では z < c，N + 1 人では z ≧ c ならば，求める n の最小値は N + 1（z は人数について増加）。 -/
theorem isLeast_thresholds {σ c : ℝ} {N : ℕ} (hσ : 0 < σ) (hN : N ≤ 1000)
    (h₁ : zScore σ N < c) (h₂ : c ≤ zScore σ (N + 1)) :
    IsLeast (thresholds σ c) (N + 1) := by
  constructor
  · intro k hk
    refine h₂.trans ?_
    have : ((N + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.1
    unfold zScore
    gcongr
  · intro n hn
    by_contra! h
    exact absurd (hn N ⟨Nat.lt_succ_iff.1 h, hN⟩) (not_le.2 h₁)

/-! ### 主定理 -/

/-- (1) (チ) H₀ は p = 0.4，(ツ) H₁ は p > 0.4。H₀ が正しいとき，R が近似的に従う正規分布の平均
（R の平均）は (テ) 0.4，分散（R の分散）は (ト) 0.00024。 -/
theorem part1 (p : ℝ) :
    (H₀ p ↔ p = 0.4) ∧ (H₁ p ↔ p > 0.4) ∧
      (H₀ p → expectation p R = 0.4 ∧ varianceR p = 0.00024) := by
  have h4 : rateα = 0.4 := by norm_num [rateα]
  refine ⟨by rw [H₀, h4], by rw [H₁, h4, gt_iff_lt], fun h ↦ ?_⟩
  rw [H₀, h4] at h
  rw [expectation_R, varianceR_eq, h]
  norm_num

/-- (2) √3 = 1.7，√5 = 2.2 として計算すると，n のとりうる最小の値は 425。 -/
theorem part2 {c : ℝ} (hc : IsCritical c) : IsLeast (thresholds (sd 1.7 2.2) c) 425 := by
  obtain ⟨hc₁, hc₂⟩ := hc.bounds
  refine isLeast_thresholds (N := 424) (by norm_num [sd]) (by norm_num) ?_ ?_
  -- 424 人では z = 0.024/0.01496 = 1.604… < 1.64
  · refine lt_trans ?_ hc₁
    norm_num [zScore, sd]
  -- 425 人では z = 0.025/0.01496 = 1.671… > 1.65
  · refine hc₂.le.trans ?_
    norm_num [zScore, sd]

/-- (2) の補足（問題の答えではない）：標準偏差を真の値 √0.00024 のまま計算すると，n のとりうる最小の値は
426。 -/
theorem part2_exact {c : ℝ} (hc : IsCritical c) : IsLeast (thresholds √0.00024 c) 426 := by
  obtain ⟨hc₁, hc₂⟩ := hc.bounds
  -- 0.01549 < √0.00024 < 0.0155
  have h₁ : 0.01549 < √0.00024 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h₂ : √0.00024 < 0.0155 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h₀ : 0 < √0.00024 := by linarith
  refine isLeast_thresholds (N := 425) h₀ (by norm_num) ?_ ?_
  -- 425 人では z = 0.025/√0.00024 = 1.613… < 1.64
  · refine lt_trans ?_ hc₁
    rw [zScore, div_lt_iff₀ h₀]
    norm_num at h₁ ⊢
    linarith
  -- 426 人では z = 0.026/√0.00024 = 1.678… > 1.65
  · refine hc₂.le.trans ?_
    rw [zScore, le_div_iff₀ h₀]
    norm_num at h₂ ⊢
    linarith

namespace Alt.SumOfTrials

/-- 各患者の結果の関数の積の期待値は，独立性により，それぞれの期待値の積。 -/
theorem expectation_prod (p : ℝ) (G : Fin 1000 → Bool → ℝ) :
    (expectation p fun ω ↦ ∏ i, G i (ω i)) =
      ∏ i, (G i true * p + G i false * (1 - p)) := by
  simp_rw [expectation, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (i : Fin 1000) (b : Bool) ↦ G i b * if b then p else 1 - p]
  simp

/-- 1人の患者 i の結果の関数 g の期待値は g(効果あり)p + g(効果なし)(1 - p)。 -/
theorem expectation_single (p : ℝ) (g : Bool → ℝ) (i : Fin 1000) :
    (expectation p fun ω ↦ g (ω i)) = g true * p + g false * (1 - p) := by
  have h := expectation_prod p fun k b ↦ if k = i then g b else 1
  have hk (k : Fin 1000) : (if k = i then g true else 1) * p + (if k = i then g false else 1) *
      (1 - p) = if k = i then g true * p + g false * (1 - p) else 1 := by
    split_ifs <;> ring
  simpa only [hk, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using h

/-- 和の期待値は期待値の和。 -/
theorem expectation_sum {ι : Type*} (s : Finset ι) (p : ℝ) (X : ι → (Fin 1000 → Bool) → ℝ) :
    (expectation p fun ω ↦ ∑ i ∈ s, X i ω) = ∑ i ∈ s, expectation p (X i) := by
  simp_rw [expectation, Finset.sum_mul]
  exact Finset.sum_comm

/-- 定数で割った量の期待値。 -/
theorem expectation_div (p : ℝ) (X : (Fin 1000 → Bool) → ℝ) (r : ℝ) :
    (expectation p fun ω ↦ X ω / r) = expectation p X / r := by
  simp_rw [expectation, div_mul_eq_mul_div, Finset.sum_div]

/-- 患者 i に効果が認められれば 1，認められなければ 0 となる確率変数を Xᵢ とすると，
R = (X₁ + ⋯ + X₁₀₀₀)/1000。 -/
theorem R_eq (ω : Fin 1000 → Bool) : R ω = (∑ i, if ω i then 1 else 0) / 1000 := by
  rw [R, Finset.sum_boole]

/-- R の平均は E(Xᵢ) = p の平均で p。 -/
theorem expectation_R (p : ℝ) : expectation p R = p := by
  have h (i : Fin 1000) : (expectation p fun ω ↦ if ω i then 1 else 0) = p := by
    simpa using expectation_single p (fun b ↦ if b then 1 else 0) i
  rw [funext R_eq, expectation_div, expectation_sum]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- 独立性により，i ≠ j のとき E((Xᵢ - p)(Xⱼ - p)) = 0。i = j のときは V(Xᵢ) = p(1 - p)。 -/
theorem expectation_mul (p : ℝ) (i j : Fin 1000) :
    (expectation p fun ω ↦ ((if ω i then 1 else 0) - p) * ((if ω j then 1 else 0) - p)) =
      if i = j then p * (1 - p) else 0 := by
  split_ifs with hij
  · subst hij
    rw [expectation_single p (fun b ↦ ((if b then 1 else 0) - p) * ((if b then 1 else 0) - p)) i]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  · have h := expectation_prod p fun k b ↦
      (if k = i then (if b then 1 else 0) - p else 1) *
        if k = j then (if b then 1 else 0) - p else 1
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [ite_true, hij, ite_false, Bool.false_eq_true]
    ring

/-- R の分散は V(X₁) + ⋯ + V(X₁₀₀₀) = 1000p(1 - p) を 1000² で割ったもの。 -/
theorem varianceR_eq (p : ℝ) : varianceR p = p * (1 - p) / 1000 := by
  have h (ω : Fin 1000 → Bool) : (R ω - p) ^ 2 =
      (∑ i, ∑ j, ((if ω i then 1 else 0) - p) * ((if ω j then 1 else 0) - p)) / 1000 ^ 2 := by
    rw [← Finset.sum_mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, R_eq]
    push_cast
    ring
  rw [varianceR, expectation_R, funext h, expectation_div, expectation_sum]
  simp_rw [expectation_sum, expectation_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- (1) 別解（独立な確率変数の和）：(チ) H₀ は p = 0.4，(ツ) H₁ は p > 0.4。H₀ が正しいとき，R が近似的に
従う正規分布の平均（R の平均）は (テ) 0.4，分散（R の分散）は (ト) 0.00024。 -/
theorem part1 (p : ℝ) :
    (H₀ p ↔ p = 0.4) ∧ (H₁ p ↔ p > 0.4) ∧
      (H₀ p → expectation p R = 0.4 ∧ varianceR p = 0.00024) := by
  have h4 : rateα = 0.4 := by norm_num [rateα]
  refine ⟨by rw [H₀, h4], by rw [H₁, h4, gt_iff_lt], fun h ↦ ?_⟩
  rw [H₀, h4] at h
  rw [expectation_R, varianceR_eq, h]
  norm_num

end Alt.SumOfTrials

end NyushiMath.Keio.Y2025.Pharmacy.Problem02
