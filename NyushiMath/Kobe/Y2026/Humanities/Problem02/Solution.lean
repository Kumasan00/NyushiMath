module

public import Mathlib
public import NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders.Solution

/-!
# 神戸大学 2026年度入試 文系 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Kobe/Y2026/Humanities/Problem02/README.md)

(1)(2) は理系 第1問 (1)(2) と共通。設定と証明は `NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders` にある。
-/

@[expose] public section

namespace NyushiMath.Kobe.Y2026.Humanities.Problem02

open NyushiMath.Kobe.Y2026.Common.DicePolynomialRemainders Polynomial

/-- (1) r(x) が 0 である確率は 1/216。 -/
theorem part1 : prob (fun (a, b, c) ↦ r a b c = 0) = 1 / 216 :=
  Common.DicePolynomialRemainders.part1

/-- (2) r(x) が 0 でなく，かつ，r(x) の次数が 0 である確率は 5/216。 -/
theorem part2 : prob (fun (a, b, c) ↦ r a b c ≠ 0 ∧ (r a b c).natDegree = 0) = 5 / 216 :=
  Common.DicePolynomialRemainders.part2

/-- 整数 m（を実数とみたもの）が性質 P をもつ整数に等しいのは，m が P をもつとき。 -/
theorem exists_int_and_eq_cast_iff (P : ℤ → Prop) (m : ℤ) :
    (∃ n : ℤ, P n ∧ (m : ℝ) = n) ↔ P m := by
  constructor
  · rintro ⟨n, hn, h⟩
    rwa [Int.cast_injective h]
  · exact fun h ↦ ⟨m, h, rfl⟩

/-- r(0) = b - a + 2c。 -/
theorem eval_zero_r (a b c : ℕ) : (r a b c).eval 0 = (((b : ℤ) - a + 2 * c : ℤ) : ℝ) := by
  rw [r_eq]
  simp

/-- r(1) = (1 - ac + 2c²) + (b - a + 2c)。 -/
theorem eval_one_r (a b c : ℕ) :
    (r a b c).eval 1 = (((1 - (a : ℤ) * c + 2 * c ^ 2) + ((b : ℤ) - a + 2 * c) : ℤ) : ℝ) := by
  rw [r_eq]
  simp

/-- r(0) = b - a + 2c が奇数であるのは，a と b の偶奇が異なるとき。 -/
theorem odd_eval_zero_r_iff (a b c : ℕ) :
    (∃ n : ℤ, Odd n ∧ (r a b c).eval 0 = n) ↔ a % 2 ≠ b % 2 := by
  rw [eval_zero_r, exists_int_and_eq_cast_iff, Int.odd_iff]
  omega

/-- δ が奇数のとき，γ + δ が偶数であるのは γ が奇数のとき。 -/
theorem even_add_iff_odd {γ δ : ℤ} (hδ : Odd δ) : Even (γ + δ) ↔ Odd γ := by
  rw [Int.even_add, ← Int.not_odd_iff_even, ← Int.not_odd_iff_even]
  tauto

/-- 1 - ac + 2c² = 1 - c(a - 2c) が奇数であるのは，c(a - 2c) が偶数，すなわち c または a が
偶数のとき。 -/
theorem odd_one_sub_mul_add_two_mul_sq_iff (a c : ℕ) :
    Odd (1 - (a : ℤ) * c + 2 * c ^ 2) ↔ c % 2 = 0 ∨ a % 2 = 0 := by
  have h : 1 - (a : ℤ) * c + 2 * c ^ 2 = 1 - c * (a - 2 * c) := by ring
  rw [h, Int.odd_sub, Int.even_mul, Int.even_sub]
  simp only [odd_one, true_iff, even_two_mul, iff_true]
  rw [Int.even_iff, Int.even_iff]
  omega

/-- r(0) が奇数かつ r(1) が偶数であるのは，a と b の偶奇が異なり，c または a が偶数のとき。 -/
theorem odd_eval_zero_r_and_even_eval_one_r_iff (a b c : ℕ) :
    ((∃ n : ℤ, Odd n ∧ (r a b c).eval 0 = n) ∧ ∃ m : ℤ, Even m ∧ (r a b c).eval 1 = m) ↔
      a % 2 ≠ b % 2 ∧ (c % 2 = 0 ∨ a % 2 = 0) := by
  rw [← odd_eval_zero_r_iff a b c, eval_one_r, exists_int_and_eq_cast_iff, eval_zero_r,
    exists_int_and_eq_cast_iff]
  constructor
  · rintro ⟨hδ, hr⟩
    exact ⟨hδ, (odd_one_sub_mul_add_two_mul_sq_iff a c).1 ((even_add_iff_odd hδ).1 hr)⟩
  · rintro ⟨hδ, hγ⟩
    exact ⟨hδ, (even_add_iff_odd hδ).2 ((odd_one_sub_mul_add_two_mul_sq_iff a c).2 hγ)⟩

/-- 1 以上 6 以下の偶数の目は 2, 4, 6 の 3 通り。 -/
theorem mem_two_four_six_iff (a : ℕ) :
    a ∈ ({2, 4, 6} : Finset ℕ) ↔ a ∈ Finset.Icc 1 6 ∧ a % 2 = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  omega

/-- 1 以上 6 以下の奇数の目は 1, 3, 5 の 3 通り。 -/
theorem mem_one_three_five_iff (a : ℕ) :
    a ∈ ({1, 3, 5} : Finset ℕ) ↔ a ∈ Finset.Icc 1 6 ∧ a % 2 = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
  omega

/-- (3) r(0) が奇数である確率は 1/2。 -/
theorem part3 : prob (fun (a, b, c) ↦ ∃ n : ℤ, Odd n ∧ (r a b c).eval 0 = n) = 1 / 2 := by
  -- 条件を満たす目の組は，a が偶数で b が奇数のものと，a が奇数で b が偶数のもの
  have h : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      ∃ n : ℤ, Odd n ∧ (r t.1 t.2.1 t.2.2).eval 0 = n} =
      ↑(({2, 4, 6} ×ˢ {1, 3, 5} ×ˢ Finset.Icc 1 6 ∪ {1, 3, 5} ×ˢ {2, 4, 6} ×ˢ Finset.Icc 1 6 :
        Finset (ℕ × ℕ × ℕ))) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, odd_eval_zero_r_iff, outcomes, Finset.mem_coe,
      Finset.mem_union, Finset.mem_product, mem_two_four_six_iff, mem_one_three_five_iff,
      Finset.mem_Icc]
    omega
  -- その個数は 3・3・6 + 3・3・6 = 108
  have hd : Disjoint ({2, 4, 6} ×ˢ {1, 3, 5} ×ˢ Finset.Icc 1 6 : Finset (ℕ × ℕ × ℕ))
      ({1, 3, 5} ×ˢ {2, 4, 6} ×ˢ Finset.Icc 1 6) := by
    rw [Finset.disjoint_product]
    left
    decide
  rw [prob, h, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd]
  simp only [Finset.card_product, Nat.card_Icc]
  norm_num

/-- (4) r(0) が奇数であり，かつ，r(1) が偶数である確率は 3/8。 -/
theorem part4 :
    prob (fun (a, b, c) ↦ (∃ n : ℤ, Odd n ∧ (r a b c).eval 0 = n) ∧
      ∃ m : ℤ, Even m ∧ (r a b c).eval 1 = m) = 3 / 8 := by
  -- 条件を満たす目の組は，c が偶数で a，b の偶奇が異なるものと，
  -- c が奇数で a が偶数，b が奇数のもの
  have h : {t ∈ (outcomes : Set (ℕ × ℕ × ℕ)) |
      (∃ n : ℤ, Odd n ∧ (r t.1 t.2.1 t.2.2).eval 0 = n) ∧
        ∃ m : ℤ, Even m ∧ (r t.1 t.2.1 t.2.2).eval 1 = m} =
      ↑(({2, 4, 6} ×ˢ {1, 3, 5} ×ˢ {2, 4, 6} ∪ {1, 3, 5} ×ˢ {2, 4, 6} ×ˢ {2, 4, 6}) ∪
        {2, 4, 6} ×ˢ {1, 3, 5} ×ˢ {1, 3, 5} : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨a, b, c⟩
    simp only [Set.mem_ofPred_eq, odd_eval_zero_r_and_even_eval_one_r_iff, outcomes,
      Finset.mem_coe, Finset.mem_union, Finset.mem_product, mem_two_four_six_iff,
      mem_one_three_five_iff, Finset.mem_Icc]
    omega
  -- その個数は (3・3・3 + 3・3・3) + 3・3・3 = 81
  have hd1 : Disjoint ({2, 4, 6} ×ˢ {1, 3, 5} ×ˢ {2, 4, 6} : Finset (ℕ × ℕ × ℕ))
      ({1, 3, 5} ×ˢ {2, 4, 6} ×ˢ {2, 4, 6}) := by
    rw [Finset.disjoint_product]
    left
    decide
  have hd2 : Disjoint ({2, 4, 6} ×ˢ {1, 3, 5} ×ˢ {2, 4, 6} ∪ {1, 3, 5} ×ˢ {2, 4, 6} ×ˢ {2, 4, 6} :
      Finset (ℕ × ℕ × ℕ)) ({2, 4, 6} ×ˢ {1, 3, 5} ×ˢ {1, 3, 5}) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_product, Finset.disjoint_product,
      Finset.disjoint_product, Finset.disjoint_product]
    constructor
    · right; right; decide
    · left; decide
  rw [prob, h, Set.ncard_coe_finset, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]
  simp only [Finset.card_product]
  norm_num

end NyushiMath.Kobe.Y2026.Humanities.Problem02
