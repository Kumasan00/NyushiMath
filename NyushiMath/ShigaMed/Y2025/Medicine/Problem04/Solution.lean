module

public import Mathlib

/-!
# 滋賀医科大学 2025年度入試 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ShigaMed/Y2025/Medicine/Problem04/README.md)

実多項式を `ℝ[X]`，整多項式を `ℤ[X]` の元で表す。f(x)，g(x) は `ℤ[X]` の元とし，実多項式，複素数係数の
多項式とみるときは `map` で係数を移す。方程式の複素数の解は，複素数係数の多項式とみたものの値が 0 に
なる複素数とする。複素数平面上の図示は，解の集合を `ℂ` の部分集合として定めることで表す。
-/

@[expose] public section

namespace NyushiMath.ShigaMed.Y2025.Medicine.Problem04

open Polynomial ComplexConjugate

/-- 多項式 f(x) = x⁴ + x² + 1。 -/
noncomputable def f : ℤ[X] := X ^ 4 + X ^ 2 + 1

/-- 多項式 g(x) = x⁴ - x² + 1。 -/
noncomputable def g : ℤ[X] := X ^ 4 - X ^ 2 + 1

/-- p(x) は，s に属する多項式（同じものをくり返し用いてよい）の積の形に表され，そのどれもが
1次以上3次以下である。係数の範囲 R は，実多項式なら ℝ，整多項式なら ℤ。 -/
def IsProductForm {R : Type*} [CommRing R] (p : R[X]) (s : Multiset R[X]) : Prop :=
  (∀ q ∈ s, 1 ≤ q.natDegree ∧ q.natDegree ≤ 3) ∧ p = s.prod

/-- (1) 実多項式 h(x) に対して，複素数 α が方程式 h(x) = 0 の解ならば，α の共役複素数もこの方程式の
解である。 -/
theorem part1 (h : ℝ[X]) (α : ℂ) (hα : (h.map (algebraMap ℝ ℂ)).eval α = 0) :
    (h.map (algebraMap ℝ ℂ)).eval (conj α) = 0 := by
  sorry

/-- (2) 方程式 f(x) = 0 の複素数の解は (-1 ± √3 i)/2，(1 ± √3 i)/2，方程式 g(x) = 0 の複素数の解は
(-√3 ± i)/2，(√3 ± i)/2 である。 -/
theorem part2 :
    {z : ℂ | (f.map (Int.castRingHom ℂ)).eval z = 0} =
        {(-1 + √3 * Complex.I) / 2, (-1 - √3 * Complex.I) / 2,
          (1 + √3 * Complex.I) / 2, (1 - √3 * Complex.I) / 2} ∧
      {z : ℂ | (g.map (Int.castRingHom ℂ)).eval z = 0} =
        {(-√3 + Complex.I) / 2, (-√3 - Complex.I) / 2,
          (√3 + Complex.I) / 2, (√3 - Complex.I) / 2} := by
  sorry

/-- (3) 1次以上3次以下の実多項式の積の形に表すと，f(x) = (x² + x + 1)(x² - x + 1)，
g(x) = (x² + √3 x + 1)(x² - √3 x + 1) である。 -/
theorem part3 :
    IsProductForm (f.map (Int.castRingHom ℝ)) {X ^ 2 + X + 1, X ^ 2 - X + 1} ∧
      IsProductForm (g.map (Int.castRingHom ℝ))
        {X ^ 2 + C √3 * X + 1, X ^ 2 - C √3 * X + 1} := by
  sorry

/-- (4) g(x) は1次以上3次以下の整多項式の積の形に表せない。 -/
theorem part4 : ¬ ∃ s : Multiset ℤ[X], IsProductForm g s := by
  sorry

end NyushiMath.ShigaMed.Y2025.Medicine.Problem04
