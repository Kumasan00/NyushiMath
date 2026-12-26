module

public import Mathlib

/-!
# 相加平均と相乗平均の関係

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- n 数の相加平均と相乗平均の関係：x₁, …, xₙ ≥ 0 のとき x₁ ⋯ xₙ ≤ ((x₁ + ⋯ + xₙ)/n)ⁿ。
  等号はすべて等しいときに限る。3 数の形 xyz ≤ ((x + y + z)/3)³（等号は x = y = z のときに限る）。
- 2 数の等号条件：x, y ≥ 0 のとき x + y = 2√(xy) ⟺ x = y。
- ax + b/x の形：a, x > 0，b ≥ 0 のとき ax + b/x ≥ 2√(ab)，等号は x = √(b/a) のときに限る。
  a = 1 の形 x + c/x ≥ 2√c（等号は x = √c）。

Mathlib には重み付きで rpow の形の `Real.geom_mean_le_arith_mean_weighted` と等号条件
`Real.geom_mean_eq_arith_mean_weighted_iff_of_pos` だけがある。2 数の不等式 2√(xy) ≤ x + y は
Mathlib の `two_mul_le_add_of_sq_le_mul hx hy (Real.sq_sqrt (mul_nonneg hx hy)).le` で得られる。
-/

@[expose] public section

namespace NyushiMath

open Finset

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ}

/-- 重みがすべて 1/n の相乗平均の n 乗は積：(∏ xᵢ^(1/n))ⁿ = ∏ xᵢ（n は s の要素の個数）。 -/
private theorem prod_rpow_one_div_card_pow (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, x i ^ ((1 : ℝ) / #s)) ^ #s = ∏ i ∈ s, x i := by
  have hn : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [← prod_pow]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i hi), one_div_mul_cancel hn, Real.rpow_one]

/-- 重みがすべて 1/n の相加平均は (∑ xᵢ)/n で，重みの和は 1（n は s の要素の個数）。 -/
private theorem sum_one_div_card_mul (hs : s.Nonempty) :
    ∑ i ∈ s, (1 : ℝ) / #s * x i = (∑ i ∈ s, x i) / #s ∧ ∑ _i ∈ s, (1 : ℝ) / #s = 1 := by
  have hn : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨by rw [← mul_sum, one_div_mul_eq_div], ?_⟩
  rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hn]

/-- 相加平均と相乗平均の関係（n 数）：x₁, …, xₙ ≥ 0 のとき x₁ ⋯ xₙ ≤ ((x₁ + ⋯ + xₙ)/n)ⁿ。 -/
theorem prod_le_sum_div_card_pow (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, x i ≤ ((∑ i ∈ s, x i) / #s) ^ #s := by
  obtain ⟨hA, hw⟩ := sum_one_div_card_mul (x := x) hs
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ (1 : ℝ) / #s) x
    (fun _ _ ↦ by positivity) hw hx
  rw [hA] at h
  rw [← prod_rpow_one_div_card_pow hs hx]
  exact pow_le_pow_left₀ (prod_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi) _) h _

/-- 相加平均と相乗平均の関係の等号（n 数）：x₁, …, xₙ ≥ 0 のとき
x₁ ⋯ xₙ = ((x₁ + ⋯ + xₙ)/n)ⁿ ⟺ x₁, …, xₙ がすべて等しい。 -/
theorem prod_eq_sum_div_card_pow_iff (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, x i = ((∑ i ∈ s, x i) / #s) ^ #s ↔ ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  obtain ⟨hA, hw⟩ := sum_one_div_card_mul (x := x) hs
  have hG : 0 ≤ ∏ i ∈ s, x i ^ ((1 : ℝ) / #s) :=
    prod_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi) _
  have hA₀ : 0 ≤ (∑ i ∈ s, x i) / #s := div_nonneg (sum_nonneg hx) (Nat.cast_nonneg _)
  rw [← prod_rpow_one_div_card_pow hs hx, pow_left_inj₀ hG hA₀ (card_ne_zero.2 hs), ← hA]
  exact Real.geom_mean_eq_arith_mean_weighted_iff_of_pos s _ x (fun _ _ ↦ by positivity) hw hx

/-- 相加平均と相乗平均の関係で等号が成り立たない場合（n 数）：x₁, …, xₙ ≥ 0 のとき
x₁ ⋯ xₙ < ((x₁ + ⋯ + xₙ)/n)ⁿ ⟺ x₁, …, xₙ の中に異なるものがある。
`prod_le_sum_div_card_pow` と `prod_eq_sum_div_card_pow_iff` から。 -/
theorem prod_lt_sum_div_card_pow_iff (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, x i < ((∑ i ∈ s, x i) / #s) ^ #s ↔ ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j := by
  rw [(prod_le_sum_div_card_pow hs hx).lt_iff_ne, Ne, prod_eq_sum_div_card_pow_iff hs hx]
  push Not
  rfl

/-- 相加平均と相乗平均の関係（3 数）：x, y, z ≥ 0 のとき xyz ≤ ((x + y + z)/3)³。
`prod_le_sum_div_card_pow` で n = 3 の場合。 -/
theorem mul_mul_le_add_add_div_three_pow {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ ((x + y + z) / 3) ^ 3 := by
  have h := prod_le_sum_div_card_pow (s := univ) (x := ![x, y, z]) univ_nonempty
    (fun i _ ↦ by fin_cases i <;> assumption)
  simpa [Fin.prod_univ_three, Fin.sum_univ_three] using h

/-- 相加平均と相乗平均の関係の等号（3 数）：x, y, z ≥ 0 のとき xyz = ((x + y + z)/3)³ ⟺ x = y = z。
`prod_eq_sum_div_card_pow_iff` で n = 3 の場合。 -/
theorem mul_mul_eq_add_add_div_three_pow_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z = ((x + y + z) / 3) ^ 3 ↔ x = y ∧ y = z := by
  have h := prod_eq_sum_div_card_pow_iff (s := univ) (x := ![x, y, z]) univ_nonempty
    (fun i _ ↦ by fin_cases i <;> assumption)
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, card_univ, Fintype.card_fin,
    Matrix.cons_val] at h
  refine h.trans ⟨fun h ↦ ⟨h 0 (by simp) 1 (by simp), h 1 (by simp) 2 (by simp)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩ i - j -
  fin_cases i <;> fin_cases j <;> rfl

/-- 相加平均と相乗平均の関係の等号が成り立たない場合（3 数）：x, y, z ≥ 0 のとき
xyz < ((x + y + z)/3)³ ⟺ x = y = z でない。`mul_mul_le_add_add_div_three_pow` と等号条件
`mul_mul_eq_add_add_div_three_pow_iff` を合わせたもの。 -/
theorem mul_mul_lt_add_add_div_three_pow_iff {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z < ((x + y + z) / 3) ^ 3 ↔ ¬(x = y ∧ y = z) := by
  rw [← mul_mul_eq_add_add_div_three_pow_iff hx hy hz]
  exact (mul_mul_le_add_add_div_three_pow hx hy hz).lt_iff_ne

/-- 相加平均と相乗平均の関係の等号（2 数）：x, y ≥ 0 のとき x + y = 2√(xy) ⟺ x = y
（(√x - √y)² = x + y - 2√(xy)）。不等式 2√(xy) ≤ x + y は Mathlib の
`two_mul_le_add_of_sq_le_mul` で得られる。 -/
theorem add_eq_two_mul_sqrt_mul_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y = 2 * √(x * y) ↔ x = y := by
  have hx' := Real.sq_sqrt hx
  have hy' := Real.sq_sqrt hy
  rw [Real.sqrt_mul hx]
  constructor
  · intro h
    have h0 : (√x - √y) ^ 2 = 0 := by linear_combination hx' + hy' + h
    have h1 : √x = √y := by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0]
    rw [← hx', ← hy', h1]
  · rintro rfl
    rw [← sq, hx']
    ring

/-- 相加平均と相乗平均の関係（ax + b/x の形）：a, x > 0，b ≥ 0 のとき ax + b/x ≥ 2√(ab)
（ax と b/x の積が ab）。 -/
theorem two_mul_sqrt_mul_le_mul_add_div {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 < x) :
    2 * √(a * b) ≤ a * x + b / x := by
  have hu : 0 ≤ a * x := by positivity
  have hv : 0 ≤ b / x := by positivity
  have h := two_mul_le_add_of_sq_le_mul hu hv (Real.sq_sqrt (mul_nonneg hu hv)).le
  rwa [show a * x * (b / x) = a * b by field_simp] at h

/-- 相加平均と相乗平均の関係の等号（ax + b/x の形）：a, x > 0，b ≥ 0 のとき
ax + b/x = 2√(ab) ⟺ x = √(b/a)（等号は ax = b/x，すなわち x² = b/a のとき）。 -/
theorem mul_add_div_eq_two_mul_sqrt_mul_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 < x) :
    a * x + b / x = 2 * √(a * b) ↔ x = √(b / a) := by
  have hu : 0 ≤ a * x := by positivity
  have hv : 0 ≤ b / x := by positivity
  rw [← show a * x * (b / x) = a * b by field_simp, add_eq_two_mul_sqrt_mul_iff hu hv,
    eq_div_iff hx.ne', eq_comm (a := x), Real.sqrt_eq_iff_mul_self_eq_of_pos hx,
    eq_div_iff ha.ne']
  constructor <;> intro h <;> linear_combination h

/-- 相加平均と相乗平均の関係（x + c/x の形）：x > 0，c ≥ 0 のとき x + c/x ≥ 2√c。
`two_mul_sqrt_mul_le_mul_add_div` で a = 1 の場合。 -/
theorem two_mul_sqrt_le_add_div {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    2 * √c ≤ x + c / x := by
  simpa using two_mul_sqrt_mul_le_mul_add_div one_pos hc hx

/-- 相加平均と相乗平均の関係の等号（x + c/x の形）：x > 0，c ≥ 0 のとき
x + c/x = 2√c ⟺ x = √c。`mul_add_div_eq_two_mul_sqrt_mul_iff` で a = 1 の場合。 -/
theorem add_div_eq_two_mul_sqrt_iff {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) :
    x + c / x = 2 * √c ↔ x = √c := by
  simpa using mul_add_div_eq_two_mul_sqrt_mul_iff one_pos hc hx

end NyushiMath
