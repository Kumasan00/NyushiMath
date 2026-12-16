module

public import Mathlib

/-!
# 一橋大学 2026年度入試 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2026/Humanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2026.Humanities.Problem01

/-- 条件：|x² - 7x + 1| = y² かつ y > 0。 -/
def Condition (x y : ℤ) : Prop := |x ^ 2 - 7 * x + 1| = y ^ 2 ∧ y > 0

/-- x² - 7x + 1 = y² のとき，4倍して平方差にすると (2x - 7 - 2y)(2x - 7 + 2y) = 45。 -/
theorem mul_eq_45 {x y : ℤ} (h : x ^ 2 - 7 * x + 1 = y ^ 2) :
    (2 * x - 7 - 2 * y) * (2 * x - 7 + 2 * y) = 45 := by
  linear_combination 4 * h

/-- 積が 45 の整数の組 (u, v) で u < v を満たすものを調べると，x² - 7x + 1 = y²，y > 0 の
整数解は (x, y) = (15, 11), (8, 3), (7, 1), (-8, 11), (-1, 3), (0, 1)。 -/
theorem eq_of_sq {x y : ℤ} (h : x ^ 2 - 7 * x + 1 = y ^ 2) (hy : y > 0) :
    (x = 15 ∧ y = 11) ∨ (x = 8 ∧ y = 3) ∨ (x = 7 ∧ y = 1) ∨ (x = -8 ∧ y = 11) ∨
      (x = -1 ∧ y = 3) ∨ (x = 0 ∧ y = 1) := by
  have huv := mul_eq_45 h
  set u := 2 * x - 7 - 2 * y with hu
  set v := 2 * x - 7 + 2 * y with hv
  have hdvd : u ∣ 45 := ⟨v, huv.symm⟩
  obtain ⟨h₁, h₂⟩ := abs_le.1 (Int.le_of_dvd (by norm_num) ((abs_dvd u 45).2 hdvd))
  interval_cases hc : u <;> omega

/-- x² - 7x + 1 < 0 となる整数 x は 1 ≤ x ≤ 6 だけ。 -/
theorem bound_of_neg {x : ℤ} (h : x ^ 2 - 7 * x + 1 < 0) : 1 ≤ x ∧ x ≤ 6 := by
  constructor <;> by_contra hx <;> push Not at hx <;> nlinarith

/-- x² - 7x + 1 = -y²，y > 0 の整数解は (x, y) = (2, 3), (5, 3)：x = 1, …, 6 での
-(x² - 7x + 1) の値 5, 9, 11, 11, 9, 5 のうち正の平方数は 9 だけ。 -/
theorem eq_of_neg_sq {x y : ℤ} (h : x ^ 2 - 7 * x + 1 = -y ^ 2) (hy : y > 0) :
    (x = 2 ∧ y = 3) ∨ (x = 5 ∧ y = 3) := by
  obtain ⟨hx₁, hx₂⟩ := bound_of_neg (x := x) (by nlinarith)
  have hy₂ : y ≤ 3 := by nlinarith [sq_nonneg (2 * x - 7)]
  interval_cases x <;> interval_cases y <;> omega

/-- 条件を満たす整数の組 (x, y) は (-8, 11), (-1, 3), (0, 1), (2, 3), (5, 3), (7, 1), (8, 3),
(15, 11) の8組。 -/
theorem main :
    {p : ℤ × ℤ | Condition p.1 p.2} =
      {(-8, 11), (-1, 3), (0, 1), (2, 3), (5, 3), (7, 1), (8, 3), (15, 11)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    Condition]
  constructor
  · rintro ⟨h, hy⟩
    rcases abs_eq (sq_nonneg y) |>.1 h with h | h
    · rcases eq_of_sq h hy with h | h | h | h | h | h <;> omega
    · rcases eq_of_neg_sq h hy with h | h <;> omega
  · rintro (h | h | h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num

namespace Alt.SumOfSquares

/-- x² - 7x + 1 = -y² を4倍すると (2x - 7)² + (2y)² = 45。 -/
theorem sq_add_sq_eq_45 {x y : ℤ} (h : x ^ 2 - 7 * x + 1 = -y ^ 2) :
    (2 * x - 7) ^ 2 + (2 * y) ^ 2 = 45 := by
  linear_combination 4 * h

/-- u² + (2y)² = 45，y > 0 ならば (2y)² ≤ 45 なので y ≤ 3（y = 1, 2, 3）。 -/
theorem le_three {u y : ℤ} (h : u ^ 2 + (2 * y) ^ 2 = 45) (hy : y > 0) : y ≤ 3 := by
  nlinarith [sq_nonneg u]

/-- k ≥ 0，k² < m < (k + 1)² ならば m は整数の2乗でない（41 = 6² + 5，29 = 5² + 4）。 -/
theorem sq_ne_of_lt_of_lt {u k m : ℤ} (hk : 0 ≤ k) (h₁ : k ^ 2 < m) (h₂ : m < (k + 1) ^ 2) :
    u ^ 2 ≠ m := by
  intro h
  rw [← sq_abs] at h
  rcases le_or_gt |u| k with hu | hu
  · nlinarith [abs_nonneg u]
  · have hu' : k + 1 ≤ |u| := hu
    nlinarith

/-- (2x - 7)² + (2y)² = 45，y > 0 の整数解は (x, y) = (2, 3), (5, 3)：y = 1, 2, 3 で
(2x - 7)² = 41, 29, 9 となり，整数 x になるのは y = 3，2x - 7 = ±3 のときだけ。 -/
theorem eq_of_sq_add_sq {x y : ℤ} (h : (2 * x - 7) ^ 2 + (2 * y) ^ 2 = 45) (hy : y > 0) :
    (x = 2 ∧ y = 3) ∨ (x = 5 ∧ y = 3) := by
  have hy₃ := le_three h hy
  interval_cases y
  · exact absurd (by linear_combination h) (sq_ne_of_lt_of_lt (u := 2 * x - 7) (k := 6)
      (m := 41) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd (by linear_combination h) (sq_ne_of_lt_of_lt (u := 2 * x - 7) (k := 5)
      (m := 29) (by norm_num) (by norm_num) (by norm_num))
  · have h9 : (2 * x - 7) ^ 2 = 3 ^ 2 := by linear_combination h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h9 with h3 | h3 <;> omega

/-- 別解（2乗の和）：条件を満たす整数の組 (x, y) は (-8, 11), (-1, 3), (0, 1), (2, 3), (5, 3),
(7, 1), (8, 3), (15, 11) の8組。 -/
theorem main :
    {p : ℤ × ℤ | Condition p.1 p.2} =
      {(-8, 11), (-1, 3), (0, 1), (2, 3), (5, 3), (7, 1), (8, 3), (15, 11)} := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    Condition]
  constructor
  · rintro ⟨h, hy⟩
    rcases abs_eq (sq_nonneg y) |>.1 h with h | h
    · rcases eq_of_sq h hy with h | h | h | h | h | h <;> omega
    · rcases eq_of_sq_add_sq (sq_add_sq_eq_45 h) hy with h | h <;> omega
  · rintro (h | h | h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num

end Alt.SumOfSquares

end NyushiMath.Hitotsubashi.Y2026.Humanities.Problem01
