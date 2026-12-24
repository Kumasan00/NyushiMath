module

public import Mathlib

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

/-- 棄却域を定める c が存在する。 -/
theorem exists_isCritical : ∃ c, IsCritical c := by
  sorry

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

/-! ### 主定理 -/

/-- (1) (チ) H₀ は p = 0.4，(ツ) H₁ は p > 0.4。H₀ が正しいとき，R が近似的に従う正規分布の平均
（R の平均）は (テ) 0.4，分散（R の分散）は (ト) 0.00024。 -/
theorem part1 (p : ℝ) :
    (H₀ p ↔ p = 0.4) ∧ (H₁ p ↔ p > 0.4) ∧
      (H₀ p → expectation p R = 0.4 ∧ varianceR p = 0.00024) := by
  sorry

/-- (2) √3 = 1.7，√5 = 2.2 として計算すると，n のとりうる最小の値は 425。 -/
theorem part2 {c : ℝ} (hc : IsCritical c) : IsLeast (thresholds (sd 1.7 2.2) c) 425 := by
  sorry

/-- (2) の補足（問題の答えではない）：標準偏差を真の値 √0.00024 のまま計算すると，n のとりうる最小の値は
426。 -/
theorem part2_exact {c : ℝ} (hc : IsCritical c) : IsLeast (thresholds √0.00024 c) 426 := by
  sorry

end NyushiMath.Keio.Y2025.Pharmacy.Problem02
