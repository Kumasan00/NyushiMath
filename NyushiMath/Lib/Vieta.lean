module

public import Mathlib

/-!
# 解と係数の関係

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 2次方程式 ax² + bx + c = 0 の相異なる2解 α, β について α + β = -b/a，αβ = c/a。
- 3次方程式 ax³ + bx² + cx + d = 0 の相異なる3解 α, β, γ について
  α + β + γ = -b/a，αβ + βγ + γα = c/a，αβγ = -d/a。

Mathlib には根の多重集合についての一般形（`Polynomial.coeff_eq_esymm_roots_of_card`）と，
もう1つの解の存在を述べる `vieta_formula_quadratic` はあるが，解を2つ・3つ与えた形はない。
実数でも複素数でも使えるよう，体 `K` で述べる。
-/

@[expose] public section

namespace NyushiMath

variable {K : Type*} [Field K]

/-- 解と係数の関係（2次方程式）：a ≠ 0 のとき，ax² + bx + c = 0 の相異なる2解 α, β について
α + β = -b/a，αβ = c/a。 -/
theorem vieta_quadratic {a b c α β : K} (ha : a ≠ 0) (hαβ : α ≠ β)
    (hα : a * α ^ 2 + b * α + c = 0) (hβ : a * β ^ 2 + b * β + c = 0) :
    α + β = -b / a ∧ α * β = c / a := by
  -- 2式の差を α - β で割ると a(α + β) + b = 0。
  have hs : a * (α + β) + b = 0 := by
    have h : (α - β) * (a * (α + β) + b) = 0 := by linear_combination hα - hβ
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hαβ)
  have hp : a * (α * β) = c := by linear_combination α * hs - hα
  constructor
  · field_simp
    linear_combination hs
  · field_simp
    linear_combination hp

/-- 解と係数の関係（3次方程式）：a ≠ 0 のとき，ax³ + bx² + cx + d = 0 の相異なる3解 α, β, γ について
α + β + γ = -b/a，αβ + βγ + γα = c/a，αβγ = -d/a。 -/
theorem vieta_cubic {a b c d α β γ : K} (ha : a ≠ 0) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hγα : γ ≠ α)
    (hα : a * α ^ 3 + b * α ^ 2 + c * α + d = 0) (hβ : a * β ^ 3 + b * β ^ 2 + c * β + d = 0)
    (hγ : a * γ ^ 3 + b * γ ^ 2 + c * γ + d = 0) :
    α + β + γ = -b / a ∧ α * β + β * γ + γ * α = c / a ∧ α * β * γ = -d / a := by
  -- 2式の差をそれぞれ α - β，α - γ で割る。
  have hq₁ : a * (α ^ 2 + α * β + β ^ 2) + b * (α + β) + c = 0 := by
    have h : (α - β) * (a * (α ^ 2 + α * β + β ^ 2) + b * (α + β) + c) = 0 := by
      linear_combination hα - hβ
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hαβ)
  have hq₂ : a * (α ^ 2 + α * γ + γ ^ 2) + b * (α + γ) + c = 0 := by
    have h : (α - γ) * (a * (α ^ 2 + α * γ + γ ^ 2) + b * (α + γ) + c) = 0 := by
      linear_combination hα - hγ
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hγα.symm)
  -- さらに差を β - γ で割ると a(α + β + γ) + b = 0。
  have hs : a * (α + β + γ) + b = 0 := by
    have h : (β - γ) * (a * (α + β + γ) + b) = 0 := by linear_combination hq₁ - hq₂
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hβγ)
  have he : a * (α * β + β * γ + γ * α) = c := by linear_combination (α + β) * hs - hq₁
  have hp : a * (α * β * γ) = -d := by
    linear_combination hα - α ^ 2 * hs + α * he
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination hs
  · field_simp
    linear_combination he
  · field_simp
    linear_combination hp

end NyushiMath
