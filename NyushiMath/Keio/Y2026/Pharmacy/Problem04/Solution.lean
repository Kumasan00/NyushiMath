module

public import Mathlib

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

/-- (2) の条件を満たす K が存在する。 -/
theorem exists_isThreshold : ∃ K, IsThreshold K := by
  sorry

/-! ### 主定理 -/

/-- (1) (ヌ) 得点が 250 点以上 270 点以下である受験生の割合は，小数第 5 位まで求めると 0.10621。 -/
theorem part1 : roundTo 5 (score.real (Set.Icc 250 270)) = 0.10621 := by
  sorry

/-- (1) (ヌ) のもう 1 つの答え：250 点，270 点を標準化した値を小数第 2 位までに丸めて正規分布表を引くと，
割合は 0.10527。 -/
theorem part1_table :
    table (roundTo 2 ((270 - 220) / 60)) - table (roundTo 2 ((250 - 220) / 60)) = 0.10527 := by
  sorry

/-- (2) (ネ) 得点が K 点以上である受験生が 50 名であるとき，K の値は整数で求めると 343。 -/
theorem part2 {K : ℝ} (hK : IsThreshold K) : round K = 343 := by
  sorry

/-- (3) X̄ は正規分布 N(220, 36) に従い（(ノ) 220，(ハ) 36），(ヒ) X̄ が 212 点以上 232 点以下となる確率は，
小数第 5 位まで求めると 0.88604。 -/
theorem part3 :
    sample.map mean = gaussianReal 220 36 ∧
      roundTo 5 (sample.real {ω | mean ω ∈ Set.Icc 212 232}) = 0.88604 := by
  sorry

/-- (3) (ヒ) のもう 1 つの答え：212 点，232 点を標準偏差 √36（(ハ) の値を代入）で標準化した値を小数第 2 位
までに丸めて正規分布表を引くと，確率は 0.88549（平均より下の部分の面積は，対称性により上側の面積として
引く）。 -/
theorem part3_table :
    table (roundTo 2 ((220 - 212) / √36)) + table (roundTo 2 ((232 - 220) / √36)) = 0.88549 := by
  sorry

end NyushiMath.Keio.Y2026.Pharmacy.Problem04
