module

public import Mathlib

/-!
# 恒等式の係数比較

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- x についての恒等式 A₀ + A₁x + ⋯ + Aₙxⁿ = 0 が成り立つならば，A₀ = A₁ = ⋯ = Aₙ = 0。
- 4次以下の場合：A₄x⁴ + A₃x³ + A₂x² + A₁x + A₀ = 0 が恒等的に成り立つならば，
  A₄ = A₃ = A₂ = A₁ = A₀ = 0。

Mathlib には多項式どうしの形（無限体上で値が一致する多項式は等しい，`Polynomial.funext`）は
あるが，係数の列で書いた恒等式の形はない。係数の列から多項式 Σ Aᵢ Xⁱ を作って
`Polynomial.funext` に渡し，係数を比べて示す。実数でも複素数でも使えるよう，無限体 `K` で述べる。

- 2次式 f は f(x) = ax² + bx + c，3次式 f は f(x) = ax³ + bx² + cx + d（a，b，c，d は f の係数）と
  書ける。

n 次以下の多項式の値の展開 f(x) = Σ aᵢxⁱ は Mathlib の `Polynomial.eval_eq_sum_range'`
（`natDegree` で上から抑えた形）・`Polynomial.eval_eq_sum_range` にある。
-/

@[expose] public section

namespace NyushiMath

open Polynomial Finset

variable {K : Type*} [Field K] [Infinite K]

/-- 恒等式の係数比較（n 次以下）：x についての恒等式 A₀ + A₁x + ⋯ + Aₙxⁿ = 0 が成り立つならば，
A₀ = A₁ = ⋯ = Aₙ = 0。 -/
theorem coeff_eq_zero_of_forall_sum_eq_zero {n : ℕ} {A : ℕ → K}
    (h : ∀ x : K, ∑ i ∈ range (n + 1), A i * x ^ i = 0) : ∀ i ≤ n, A i = 0 := by
  -- 多項式 Σ Aᵢ Xⁱ はすべての x で値が 0 なので，零多項式。
  have hp : ∑ j ∈ range (n + 1), C (A j) * X ^ j = 0 :=
    Polynomial.funext fun x ↦ by simpa [eval_finsetSum] using h x
  intro i hi
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Nat.lt_succ_of_le hi] using
    congrArg (fun p : K[X] ↦ p.coeff i) hp

/-- 恒等式の係数比較（4次以下）：x についての恒等式 A₄x⁴ + A₃x³ + A₂x² + A₁x + A₀ = 0 が
成り立つならば，A₄ = A₃ = A₂ = A₁ = A₀ = 0。`coeff_eq_zero_of_forall_sum_eq_zero` で n = 4 の場合。 -/
theorem coeffs_eq_zero_of_forall_quartic {A₄ A₃ A₂ A₁ A₀ : K}
    (h : ∀ x : K, A₄ * x ^ 4 + A₃ * x ^ 3 + A₂ * x ^ 2 + A₁ * x + A₀ = 0) :
    A₄ = 0 ∧ A₃ = 0 ∧ A₂ = 0 ∧ A₁ = 0 ∧ A₀ = 0 := by
  have hA := coeff_eq_zero_of_forall_sum_eq_zero (n := 4)
    (A := fun i ↦ [A₀, A₁, A₂, A₃, A₄].getD i 0) fun x ↦ by
      simp [sum_range_succ]
      linear_combination h x
  exact ⟨hA 4 le_rfl, hA 3 (by norm_num), hA 2 (by norm_num), hA 1 (by norm_num),
    hA 0 (by norm_num)⟩

/-- 2次式の展開：2次式 f は f(x) = ax² + bx + c（a = f の x² の係数，b = x の係数，c = 定数項）と
書ける。Mathlib の `Polynomial.eval_eq_sum_range` で次数が 2 の場合。 -/
theorem eval_eq_of_natDegree_eq_two {R : Type*} [CommSemiring R] {f : R[X]} (hf : f.natDegree = 2)
    (x : R) : f.eval x = f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
  rw [eval_eq_sum_range, hf]
  simp [sum_range_succ]
  ring

/-- 3次式の展開：3次式 f は f(x) = ax³ + bx² + cx + d（a = f の x³ の係数，b = x² の係数，
c = x の係数，d = 定数項）と書ける。Mathlib の `Polynomial.eval_eq_sum_range` で次数が 3 の場合。 -/
theorem eval_eq_of_natDegree_eq_three {R : Type*} [CommSemiring R] {f : R[X]}
    (hf : f.natDegree = 3) (x : R) :
    f.eval x = f.coeff 3 * x ^ 3 + f.coeff 2 * x ^ 2 + f.coeff 1 * x + f.coeff 0 := by
  rw [eval_eq_sum_range, hf]
  simp [sum_range_succ]
  ring

end NyushiMath
