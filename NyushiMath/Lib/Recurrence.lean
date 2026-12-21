module

public import Mathlib
import NyushiMath.Lib.Vieta

/-!
# 漸化式の一般項

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- 2項間漸化式 aₙ₊₁ = p aₙ + q（p ≠ 1）：α = q/(1 - p) とおくと aₙ - α = (a₀ - α) pⁿ。
  α は特性方程式 α = p α + q の解。
- 3項間漸化式 aₙ₊₂ = p aₙ₊₁ + q aₙ：特性方程式 x² = p x + q の2解（重解でもよい）を α, β とすると
  aₙ₊₁ - α aₙ = (a₁ - α a₀) βⁿ。これから，α ≠ β なら aₙ = c₁ αⁿ + c₂ βⁿ，
  重解 α ≠ 0 なら aₙ = (c₁ + c₂ n) αⁿ（c₁, c₂ は a₀, a₁ から決まる）。
  Mathlib の `LinearRecurrence` は解空間の一般論で，この形の一般項はない。
- 等差数列 aₙ₊₁ = aₙ + d：aₙ = a₀ + nd。
- 階差数列 bₖ = aₖ₊₁ - aₖ（k ≧ m）：n ≧ m で aₙ = aₘ + Σ_{k=m}^{n-1} bₖ。
  Mathlib の `Finset.sum_Ico_sub` は望遠鏡和そのもので，漸化式が k ≧ m でだけ成り立つ形はない。

添字は 0 から始める。等差数列・等比数列と2項間漸化式には，受験でふつうの a₁ から始まる形
（aₙ = a₁ rⁿ⁻¹ など。`_of_one_le`）も，階差数列には aₙ₊₁ = a₁ + Σ_{k=1}^{n} bₖ の形も置く。
3項間漸化式で 1 から始まる数列は `fun n ↦ a (n + 1)` に，1つおきの漸化式は `fun k ↦ a (2 * k)`
などに適用する。
-/

@[expose] public section

namespace NyushiMath

/-- 等差数列の一般項：aₙ₊₁ = aₙ + d なら aₙ = a₀ + nd。 -/
theorem eq_add_mul_of_succ {R : Type*} [Semiring R] {a : ℕ → R} {d : R}
    (h : ∀ n, a (n + 1) = a n + d) (n : ℕ) : a n = a 0 + n * d := by
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih, Nat.cast_succ, add_one_mul, add_assoc]

/-- 等差数列の一般項（1始まり）：n ≧ 1 で aₙ₊₁ = aₙ + d なら，n ≧ 1 で aₙ = a₁ + (n - 1)d。
`eq_add_mul_of_succ` を a₁ から始まる数列 {aₘ₊₁} に使ったもの。 -/
theorem eq_add_mul_of_succ_of_one_le {R : Type*} [Ring R] {a : ℕ → R} {d : R}
    (h : ∀ n ≥ 1, a (n + 1) = a n + d) {n : ℕ} (hn : 1 ≤ n) : a n = a 1 + ((n : R) - 1) * d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.cast_succ, add_sub_cancel_right]
  exact eq_add_mul_of_succ (a := fun m ↦ a (m + 1)) (fun m ↦ h (m + 1) (by omega)) m

/-- 階差数列の公式：k ≧ m で aₖ₊₁ - aₖ = bₖ（{bₖ} は {aₖ} の階差数列）なら，n ≧ m で
aₙ = aₘ + Σ_{k=m}^{n-1} bₖ。 -/
theorem eq_add_sum_of_succ_sub {M : Type*} [AddCommGroup M] {a b : ℕ → M} {m : ℕ}
    (h : ∀ k ≥ m, a (k + 1) - a k = b k) {n : ℕ} (hn : m ≤ n) :
    a n = a m + ∑ k ∈ Finset.Ico m n, b k := by
  rw [← Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_Ico.1 hk).1, Finset.sum_Ico_sub a hn]
  abel

/-- 階差数列の公式（1始まり）：k ≧ 1 で aₖ₊₁ - aₖ = bₖ なら，aₙ₊₁ = a₁ + Σ_{k=1}^{n} bₖ
（n ≧ 2 で aₙ = a₁ + Σ_{k=1}^{n-1} bₖ を，n を n + 1 にずらして書いたもの）。
`eq_add_sum_of_succ_sub` で m = 1 の場合。 -/
theorem succ_eq_add_sum_Icc_of_succ_sub {M : Type*} [AddCommGroup M] {a b : ℕ → M}
    (h : ∀ k ≥ 1, a (k + 1) - a k = b k) (n : ℕ) :
    a (n + 1) = a 1 + ∑ k ∈ Finset.Icc 1 n, b k := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  exact eq_add_sum_of_succ_sub h (by omega)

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

/-- 等比数列の一般項（1始まり）：n ≧ 1 で aₙ₊₁ = r aₙ なら，n ≧ 1 で aₙ = a₁ rⁿ⁻¹。
`eq_mul_pow_of_succ` を a₁ から始まる数列 {aₘ₊₁} に使ったもの。 -/
theorem eq_mul_pow_of_succ_of_one_le {a : ℕ → K} {r : K} (h : ∀ n ≥ 1, a (n + 1) = r * a n)
    {n : ℕ} (hn : 1 ≤ n) : a n = a 1 * r ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact eq_mul_pow_of_succ (a := fun m ↦ a (m + 1)) (fun m ↦ h (m + 1) (by omega)) m

/-- 2項間漸化式の一般項（1始まり）：n ≧ 1 で aₙ₊₁ = p aₙ + q，p ≠ 1 のとき，α = q/(1 - p) とおくと
n ≧ 1 で aₙ = (a₁ - α) pⁿ⁻¹ + α。`eq_of_succ_eq_mul_add` を a₁ から始まる数列 {aₘ₊₁} に
使ったもの。 -/
theorem eq_of_succ_eq_mul_add_of_one_le {a : ℕ → K} {p q : K} (hp : p ≠ 1)
    (h : ∀ n ≥ 1, a (n + 1) = p * a n + q) {n : ℕ} (hn : 1 ≤ n) :
    a n = (a 1 - q / (1 - p)) * p ^ (n - 1) + q / (1 - p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  exact eq_of_succ_eq_mul_add (a := fun m ↦ a (m + 1)) hp (fun m ↦ h (m + 1) (by omega)) m

/-- 3項間漸化式の変形：aₙ₊₂ = p aₙ₊₁ + q aₙ で，α + β = p，αβ = -q（α, β は特性方程式
x² = p x + q の2解。重解でもよい）のとき，{aₙ₊₁ - α aₙ} は公比 β の等比数列で
aₙ₊₁ - α aₙ = (a₁ - α a₀) βⁿ。 -/
theorem succ_sub_mul_eq_of_add_two_eq {a : ℕ → K} {p q α β : K} (hp : α + β = p)
    (hq : α * β = -q) (h : ∀ n, a (n + 2) = p * a (n + 1) + q * a n) (n : ℕ) :
    a (n + 1) - α * a n = (a 1 - α * a 0) * β ^ n := by
  have hb := eq_mul_pow_of_succ (a := fun n ↦ a (n + 1) - α * a n) (r := β)
    (fun n ↦ by simp only [h]; linear_combination -a (n + 1) * hp + a n * hq) n
  simpa using hb

/-- 3項間漸化式の一般項：aₙ₊₂ = p aₙ₊₁ + q aₙ で，特性方程式 x² = p x + q が相異なる2解
α, β をもつとき，aₙ = c₁ αⁿ + c₂ βⁿ，c₁ = (a₁ - β a₀)/(α - β)，c₂ = (α a₀ - a₁)/(α - β)。
`succ_sub_mul_eq_of_add_two_eq` を (α, β) と (β, α) で使い，2式の差をとる。 -/
theorem eq_of_add_two_eq {a : ℕ → K} {p q α β : K} (hαβ : α ≠ β)
    (hα : α ^ 2 = p * α + q) (hβ : β ^ 2 = p * β + q)
    (h : ∀ n, a (n + 2) = p * a (n + 1) + q * a n) (n : ℕ) :
    a n = (a 1 - β * a 0) / (α - β) * α ^ n + (α * a 0 - a 1) / (α - β) * β ^ n := by
  have hd : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  -- 解と係数の関係 α + β = p，αβ = -q。
  obtain ⟨hp, hq⟩ := vieta_quadratic (a := (1 : K)) (b := -p) (c := -q) one_ne_zero hαβ
    (by linear_combination hα) (by linear_combination hβ)
  rw [neg_neg, div_one] at hp
  rw [div_one] at hq
  -- aₙ₊₁ - β aₙ は公比 α，aₙ₊₁ - α aₙ は公比 β の等比数列。
  have hA := succ_sub_mul_eq_of_add_two_eq (by rwa [add_comm]) (by rwa [mul_comm]) h n
  have hB := succ_sub_mul_eq_of_add_two_eq hp hq h n
  field_simp
  linear_combination hA - hB

/-- 3項間漸化式の一般項（重解）：aₙ₊₂ = p aₙ₊₁ + q aₙ で，特性方程式 x² = p x + q が
重解 α ≠ 0 をもつ（2α = p，α² = -q）とき，aₙ = (a₀ + ((a₁ - α a₀)/α) n) αⁿ。
`succ_sub_mul_eq_of_add_two_eq` で β = α の場合から，aₙ/αⁿ が等差数列になる。 -/
theorem eq_of_add_two_eq_of_double_root {a : ℕ → K} {p q α : K} (hα : α ≠ 0) (hp : 2 * α = p)
    (hq : α ^ 2 = -q) (h : ∀ n, a (n + 2) = p * a (n + 1) + q * a n) (n : ℕ) :
    a n = (a 0 + (a 1 - α * a 0) / α * n) * α ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- aₙ₊₁ = α aₙ + (a₁ - α a₀) αⁿ。
    have hb := succ_sub_mul_eq_of_add_two_eq (α := α) (β := α) (by linear_combination hp)
      (by linear_combination hq) h n
    rw [show a (n + 1) = α * a n + (a 1 - α * a 0) * α ^ n by linear_combination hb, ih]
    push_cast
    field_simp
    ring

end NyushiMath
