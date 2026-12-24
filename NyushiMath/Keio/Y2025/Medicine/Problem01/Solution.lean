module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/Medicine/Problem01/README.md)

確率変数の確率は，その分布（`ℝ` 上の確率測度）で表す。(1) の表の値は，小数第5位を四捨五入した値とみる。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.Medicine.Problem01

open Filter MeasureTheory ProbabilityTheory Real

/-- (1) の p(u)：標準正規分布 N(0, 1) に従う確率変数 Z が 0 ≦ Z ≦ u となる確率。 -/
noncomputable def p (u : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Icc 0 u)

/-- (1) の表の1列：p(u) の小数第5位を四捨五入した値が m / 10000 である。 -/
def TableEntry (u : ℝ) (m : ℤ) : Prop := round (10000 * p u) = m

/-- (1) の表：u = 0.67，1.00，1.64，1.80，2.00，2.50 に対する p(u) の値。 -/
def Table : Prop :=
  TableEntry 0.67 2486 ∧ TableEntry 1.00 3413 ∧ TableEntry 1.64 4495 ∧
    TableEntry 1.80 4641 ∧ TableEntry 2.00 4772 ∧ TableEntry 2.50 4938

/-- (1) の身長（cm）の分布：平均 158，標準偏差 5（分散 5²）の正規分布。 -/
noncomputable def heightDist : Measure ℝ := gaussianReal 158 (5 ^ 2)

/-- (1) の表の値は正しい（主定理 `part1` の仮定 `Table` は満たされる）。 -/
theorem table : Table := by
  sorry

/-- (1) 身長が x cm の生徒は，身長が低い方から 2.5% の中に入る：身長が x cm 以下の生徒の割合が 2.5% 以下
である。 -/
def InLowest (x : ℝ) : Prop := 100 * heightDist.real (Set.Iic x) ≤ 2.5

/-- (1) (あ) 身長が 153 cm 以上 170.5 cm 以下の生徒の割合（%）は，小数第1位を四捨五入すると 84。
(い) 「身長が n cm 以下の生徒は，低い方から 2.5% の中に入る」が成り立つ最も大きい整数 n は 148
（逆向きの「2.5% の中に入る生徒の身長は n cm 以下」と読むと，最も大きい n は存在しない）。 -/
theorem part1 (h : Table) :
    round (100 * heightDist.real (Set.Icc 153 170.5)) = 84 ∧
      IsGreatest {n : ℤ | ∀ x : ℝ, x ≤ n → InLowest x} 148 := by
  sorry

/-- (2) の条件：f は，とりうる値の範囲が a ≦ X ≦ b である連続型確率変数 X の確率密度関数である
（a ≦ x ≦ b で f(x) ≧ 0，全確率 ∫ₐᵇ f(x) dx は 1）。 -/
def IsDensity (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc a b, 0 ≤ f x) ∧ ∫ x in a..b, f x = 1

/-- (2) (う) f(x) = rx log x（1 ≦ x ≦ e）が確率密度関数になるのは r = 4/(e² + 1) のとき。 -/
theorem part2 (r : ℝ) :
    IsDensity 1 (exp 1) (fun x ↦ r * x * log x) ↔ r = 4 / (exp 1 ^ 2 + 1) := by
  sorry

/-- (3) (え) (1/n) Σ_{k=1}^{n} sin³(kπ/(2n)) の極限は 4/(3π)。 -/
theorem part3 :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, sin (k * π / (2 * n)) ^ 3)
      atTop (nhds (4 / (3 * π))) := by
  sorry

/-- (4) の条件：α，β，γ は方程式 z³ = 12(1 + √3 i) の異なる3つの解である。 -/
def IsRoots (α β γ : ℂ) : Prop :=
  α ≠ β ∧ β ≠ γ ∧ γ ≠ α ∧ ∀ z ∈ ({α, β, γ} : Set ℂ), z ^ 3 = 12 * (1 + √3 * Complex.I)

/-- (4) の方程式は異なる3つの解をもつ。 -/
theorem exists_isRoots : ∃ α β γ, IsRoots α β γ := by
  sorry

/-- (4) の複素数平面上の △ABC の面積。頂点は A(α)，B(β)，C(γ)。 -/
noncomputable def area (α β γ : ℂ) : ℝ := (volume (convexHull ℝ {α, β, γ})).toReal

/-- (4) (お) △ABC の面積を 3ˢ と表すと，s = 13/6。 -/
theorem part4 {α β γ : ℂ} (h : IsRoots α β γ) (s : ℝ) :
    area α β γ = 3 ^ s ↔ s = 13 / 6 := by
  sorry

/-- (5) の条件：c ≠ 0 または d ≠ 0，a ≧ 0，b ≧ 0，(a√2 + b)/(c√2 + d) = 2√2，ad + bc = 18。 -/
def Admissible (a b c d : ℤ) : Prop :=
  (c ≠ 0 ∨ d ≠ 0) ∧ 0 ≤ a ∧ 0 ≤ b ∧ (a * √2 + b) / (c * √2 + d) = 2 * √2 ∧ a * d + b * c = 18

/-- (5) 条件を満たす整数の組 (a, b, c, d) は (6, 0, 0, 3)，(2, 8, 2, 1)。 -/
theorem part5 :
    {(a, b, c, d) : ℤ × ℤ × ℤ × ℤ | Admissible a b c d} = {(6, 0, 0, 3), (2, 8, 2, 1)} := by
  sorry

end NyushiMath.Keio.Y2025.Medicine.Problem01
