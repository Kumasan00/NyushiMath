module

public import Mathlib

/-!
# 漸化式の一般項

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 2項間漸化式 aₙ₊₁ = p aₙ + q（p ≠ 1）：α = q/(1 - p) とおくと aₙ - α = (a₀ - α) pⁿ。
  α は特性方程式 α = p α + q の解。
- 3項間漸化式 aₙ₊₂ = p aₙ₊₁ + q aₙ：特性方程式 x² = p x + q が相異なる2解 α, β をもつとき
  aₙ = c₁ αⁿ + c₂ βⁿ（c₁, c₂ は a₀, a₁ から決まる）。
  Mathlib の `LinearRecurrence` は解空間の一般論で，この形の一般項はない。

添字は 0 から始める。1 から始まる数列は `fun n ↦ a (n + 1)` に，
1つおきの漸化式は `fun k ↦ a (2 * k)` などに適用する。
-/

@[expose] public section

namespace NyushiMath

variable {K : Type*} [Field K]

/-- 等比数列の一般項：aₙ₊₁ = r aₙ なら aₙ = a₀ rⁿ。 -/
theorem eq_mul_pow_of_succ {a : ℕ → K} {r : K} (h : ∀ n, a (n + 1) = r * a n) (n : ℕ) :
    a n = a 0 * r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih, pow_succ]; ring

/-- 2項間漸化式の一般項：aₙ₊₁ = p aₙ + q，p ≠ 1 のとき，α = q/(1 - p)（特性方程式
α = p α + q の解）とおくと aₙ = (a₀ - α) pⁿ + α。 -/
theorem eq_of_succ_eq_mul_add {a : ℕ → K} {p q : K} (hp : p ≠ 1)
    (h : ∀ n, a (n + 1) = p * a n + q) (n : ℕ) :
    a n = (a 0 - q / (1 - p)) * p ^ n + q / (1 - p) := by
  have h1 : (1 : K) - p ≠ 0 := sub_ne_zero.mpr hp.symm
  -- bₙ = aₙ - α は公比 p の等比数列。
  have hb := eq_mul_pow_of_succ (a := fun n ↦ a n - q / (1 - p)) (r := p) (fun n ↦ by
    simp only [h]
    field_simp
    ring) n
  linear_combination hb

/-- 3項間漸化式の一般項：aₙ₊₂ = p aₙ₊₁ + q aₙ で，特性方程式 x² = p x + q が相異なる2解
α, β をもつとき，aₙ = c₁ αⁿ + c₂ βⁿ，c₁ = (a₁ - β a₀)/(α - β)，c₂ = (α a₀ - a₁)/(α - β)。 -/
theorem eq_of_add_two_eq {a : ℕ → K} {p q α β : K} (hαβ : α ≠ β)
    (hα : α ^ 2 = p * α + q) (hβ : β ^ 2 = p * β + q)
    (h : ∀ n, a (n + 2) = p * a (n + 1) + q * a n) (n : ℕ) :
    a n = (a 1 - β * a 0) / (α - β) * α ^ n + (α * a 0 - a 1) / (α - β) * β ^ n := by
  have hd : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  -- 解と係数の関係 p = α + β，q = -αβ。
  have hp : p = α + β := by
    have : (α - β) * (α + β - p) = 0 := by linear_combination hα - hβ
    linear_combination -((mul_eq_zero.mp this).resolve_left hd)
  have hq : q = -(α * β) := by linear_combination -hα - α * hp
  -- aₙ₊₁ - β aₙ は公比 α，aₙ₊₁ - α aₙ は公比 β の等比数列。
  have hA := eq_mul_pow_of_succ (a := fun n ↦ a (n + 1) - β * a n) (r := α)
    (fun n ↦ by simp only [h, hp, hq]; ring) n
  have hB := eq_mul_pow_of_succ (a := fun n ↦ a (n + 1) - α * a n) (r := β)
    (fun n ↦ by simp only [h, hp, hq]; ring) n
  simp only [zero_add] at hA hB
  field_simp
  linear_combination hA - hB

end NyushiMath
