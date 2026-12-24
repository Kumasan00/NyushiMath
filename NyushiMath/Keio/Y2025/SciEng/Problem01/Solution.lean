module

public import Mathlib

/-!
# 慶應義塾大学 2025年度入試 理工学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem01

open Complex

/-! ### (1) -/

/-- (1) (ア) 中心 (4√3 + i)/3，(イ) 半径 4/3：方程式 |z + i| = 2|z - √3| を満たす点 z 全体は，
中心 (4√3 + i)/3，半径 4/3 の円である。 -/
theorem part1 :
    {z : ℂ | ‖z + I‖ = 2 * ‖z - √3‖} = {z | ‖z - (4 * √3 + I) / 3‖ = 4 / 3} := by
  sorry

/-! ### (2) -/

/-- a_n：1 から n までの自然数の中で 6 または 8 または 9 で割り切れるものの個数。 -/
def a (n : ℕ) : ℕ := Finset.card {k ∈ Finset.Icc 1 n | 6 ∣ k ∨ 8 ∣ k ∨ 9 ∣ k}

/-- (2) (ウ) a₃₀ = 9，(エ) a_n = 1000 を満たす最大の n は 3275。 -/
theorem part2 : a 30 = 9 ∧ IsGreatest {n | a n = 1000} 3275 := by
  sorry

/-! ### (3) -/

/-- 関数 g(x) = x³ + x。 -/
def g (x : ℝ) : ℝ := x ^ 3 + x

/-- h は g の微分可能な逆関数 g⁻¹：すべての実数 x で h(g(x)) = x，g(h(x)) = x。 -/
def IsInverse (h : ℝ → ℝ) : Prop :=
  Function.LeftInverse h g ∧ Function.RightInverse h g ∧ Differentiable ℝ h

/-- 条件：関数 t²x² - f(g⁻¹(x)) は x = t³ + t で極値をとる（h は g⁻¹）。 -/
def HasExtremum (f h : ℝ → ℝ) (t : ℝ) : Prop :=
  IsLocalExtr (fun x ↦ t ^ 2 * x ^ 2 - f (h x)) (t ^ 3 + t)

/-- g は微分可能な逆関数をもつ。 -/
theorem exists_isInverse : ∃ h, IsInverse h := by
  sorry

/-- g の微分可能な逆関数 h に対して，(3) の条件をすべて満たす f が存在する：任意の t に対して極値の条件を
満たし，f(0) = -2 となる微分可能な関数 f がある。 -/
theorem exists_hasExtremum {h : ℝ → ℝ} (hh : IsInverse h) :
    ∃ f, Differentiable ℝ f ∧ (∀ t, HasExtremum f h t) ∧ f 0 = -2 := by
  sorry

/-- (3) (オ) 定数 t に対して，t²x² - f(g⁻¹(x)) が x = t³ + t で極値をとるとき，
f'(t) = 6t⁷ + 8t⁵ + 2t³，(カ) 任意の定数 t に対してそうなるとき，f(0) = -2 ならば f(1) = 7/12。 -/
theorem part3 {f h : ℝ → ℝ} (hf : Differentiable ℝ f) (hh : IsInverse h) :
    (∀ t, HasExtremum f h t → deriv f t = 6 * t ^ 7 + 8 * t ^ 5 + 2 * t ^ 3) ∧
      ((∀ t, HasExtremum f h t) → f 0 = -2 → f 1 = 7 / 12) := by
  sorry

end NyushiMath.Keio.Y2025.SciEng.Problem01
