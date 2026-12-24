module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 商学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Commerce/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Commerce.Problem01

open MeasureTheory Real

/-! ### (i) -/

/-- 5 個の値 25，13，19，c，31 からなるデータ。 -/
def data (c : ℝ) : Fin 5 → ℝ := ![25, 13, 19, c, 31]

/-- 5 個の値からなるデータの平均値。 -/
noncomputable def mean (x : Fin 5 → ℝ) : ℝ := (∑ i, x i) / 5

/-- 5 個の値からなるデータの分散：偏差（平均値との差）の 2 乗の平均値。 -/
noncomputable def variance (x : Fin 5 → ℝ) : ℝ := mean fun i ↦ (x i - mean x) ^ 2

/-- (i) (1)(2) データの平均値が c + 4 であるのは c = 17 のとき。(3)(4) そのとき（(1)(2) の値を代入），
データの分散は 40。 -/
theorem part1 (c : ℝ) : (mean (data c) = c + 4 ↔ c = 17) ∧ variance (data 17) = 40 := by
  sorry

/-! ### (ii) -/

/-- 空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 平面 α 上の，中心 c，半径 r の円：α 上の点で c からの距離が r であるもの全体。 -/
def circle (α : AffineSubspace ℝ Space) (c : Space) (r : ℝ) : Set Space :=
  {P | P ∈ α ∧ dist P c = r}

/-- (ii) の対象：点 A を中心とする半径 3 の球（球面）を，点 B を含む平面 α で切断してできる円（中心 c は
α 上，半径 r は正）の半径 r の値全体。 -/
def radii (A B : Space) : Set ℝ :=
  {r | ∃ (α : AffineSubspace ℝ Space) (c : Space), Module.finrank ℝ α.direction = 2 ∧ B ∈ α ∧
    c ∈ α ∧ 0 < r ∧ (α : Set Space) ∩ Metric.sphere A 3 = circle α c r}

/-- (ii) 2 点 A，B 間の距離が 1 のとき，切断してできる円の半径の (5) 最大値は 3，(6)(7) 最小値は
2√2。 -/
theorem part2 (A B : Space) (hAB : dist A B = 1) :
    IsGreatest (radii A B) 3 ∧ IsLeast (radii A B) (2 * √2) := by
  sorry

/-! ### (iii) -/

/-- (iii) (8)(9)(10)(11) 不等式 log₂ x ≦ y ≦ 9 を満たす正の整数の組 (x, y) は 1022 組存在する。 -/
theorem part3 :
    {(x, y) : ℕ × ℕ | 0 < x ∧ 0 < y ∧ logb 2 x ≤ y ∧ y ≤ 9}.encard = 1022 := by
  sorry

/-! ### (iv) -/

/-- 関数 f(θ) = |∫₀¹ (x + sin θ) dx|。 -/
noncomputable def f (θ : ℝ) : ℝ := |∫ x in (0 : ℝ)..1, (x + sin θ)|

/-- (iv) -π/2 ≦ θ ≦ π/2 の範囲で，f(θ) は (12)(13)(14) θ = -π/6 のとき（そのときに限り）(15) 最小値 0 を，
(16)(17) θ = π/2 のとき（そのときに限り）(18)(19) 最大値 3/2 をとる。 -/
theorem part4 :
    IsLeast (f '' Set.Icc (-π / 2) (π / 2)) 0 ∧
      {θ ∈ Set.Icc (-π / 2) (π / 2) | f θ = 0} = {-π / 6} ∧
    IsGreatest (f '' Set.Icc (-π / 2) (π / 2)) (3 / 2) ∧
      {θ ∈ Set.Icc (-π / 2) (π / 2) | f θ = 3 / 2} = {π / 2} := by
  sorry

/-! ### (v) -/

/-- 4 点 (0, 0)，(1, 0)，(1, 1)，(0, 1) を頂点とする正方形（内部と周）。 -/
def square : Set (ℝ × ℝ) := convexHull ℝ {(0, 0), (1, 0), (1, 1), (0, 1)}

/-- 放物線 y = ax²。 -/
def parabola (a : ℝ) : Set (ℝ × ℝ) := {p | p.2 = a * p.1 ^ 2}

/-- 正方形を放物線 y = ax² によって分けてできる図形の全体：正方形から放物線を除いた集合の連結成分の閉包
（図形は境界を含む）。 -/
def parts (a : ℝ) : Set (Set (ℝ × ℝ)) :=
  {U | ∃ p ∈ square \ parabola a, U = closure (connectedComponentIn (square \ parabola a) p)}

/-- (v) の条件：正方形は放物線 y = ax² によって 2 つの図形 U，V に分けられ，U と V の面積が等しい。 -/
def EqualAreas (a : ℝ) : Prop := ∃ U V, U ≠ V ∧ parts a = {U, V} ∧ volume U = volume V

/-- a > 0 のとき，正方形は放物線 y = ax² によってちょうど 2 つの図形に分けられる。 -/
theorem encard_parts {a : ℝ} (ha : 0 < a) : (parts a).encard = 2 := by
  sorry

/-- (v) (20)(21)(22) 正の定数 a について，2 つの図形の面積が等しくなるのは a = 16/9 のとき。 -/
theorem part5 {a : ℝ} (ha : 0 < a) : EqualAreas a ↔ a = 16 / 9 := by
  sorry

end NyushiMath.Keio.Y2025.Commerce.Problem01
