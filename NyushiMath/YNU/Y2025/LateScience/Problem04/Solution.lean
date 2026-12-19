module

public import Mathlib

/-!
# 横浜国立大学 2025年度入試 後期 理系 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2025/LateScience/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2025.LateScience.Problem04

/-- aₙ = [∛n + 1/3]（[x] は x 以下の最大の整数）。n = 1, 2, 3, … で用いる。 -/
noncomputable def a (n : ℕ) : ℤ := ⌊(n : ℝ) ^ (1 / 3 : ℝ) + 1 / 3⌋

/-- bₙ = n + aₙ²。n = 1, 2, 3, … で用いる。 -/
noncomputable def b (n : ℕ) : ℤ := n + a n ^ 2

/-- 整数 k について，k ≤ aₙ ⟺ (k - 1/3)³ ≤ n
（k ≤ ∛n + 1/3 ⟺ k - 1/3 ≤ ∛n ⟺ (k - 1/3)³ ≤ n）。 -/
theorem le_a_iff (n : ℕ) (k : ℤ) : k ≤ a n ↔ ((k : ℝ) - 1 / 3) ^ 3 ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [a, Int.le_floor, ← sub_le_iff_le_add]
  rcases le_or_gt ((k : ℝ) - 1 / 3) 0 with hk | hk
  · -- k - 1/3 ≤ 0 のときは両辺とも成り立つ
    have h1 : ((k : ℝ) - 1 / 3) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      hk.trans (Real.rpow_nonneg hn _)
    have h2 : ((k : ℝ) - 1 / 3) ^ 3 ≤ n :=
      (Odd.pow_nonpos (by decide) hk).trans hn
    exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  · have h := Real.le_rpow_inv_iff_of_pos hk.le hn (by norm_num : (0 : ℝ) < 3)
    rw [← one_div, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact_mod_cast h

/-- 整数 k について，aₙ = k ⟺ (k - 1/3)³ ≤ n < (k + 2/3)³。 -/
theorem a_eq_iff (n : ℕ) (k : ℤ) :
    a n = k ↔ ((k : ℝ) - 1 / 3) ^ 3 ≤ n ∧ (n : ℝ) < ((k : ℝ) + 2 / 3) ^ 3 := by
  have h := le_a_iff n (k + 1)
  push_cast at h
  rw [show (k : ℝ) + 1 - 1 / 3 = k + 2 / 3 by ring] at h
  rw [← le_a_iff, ← not_le, ← h, le_antisymm_iff, Int.add_one_le_iff, not_lt]
  tauto

/-- n ≥ 1 のとき aₙ ≥ 1（(2/3)³ = 8/27 ≤ n）。 -/
theorem one_le_a {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rw [le_a_iff]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  norm_num
  linarith

/-- aₙ ≥ 0（(-1/3)³ ≤ n）。 -/
theorem a_nonneg (n : ℕ) : 0 ≤ a n := by
  rw [le_a_iff]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  norm_num
  linarith

/-- aₙ₊₁ - aₙ は 0 または 1（0 < ∛(n+1) - ∛n < 1 による）。 -/
theorem a_succ_eq (n : ℕ) : a (n + 1) = a n ∨ a (n + 1) = a n + 1 := by
  have h0 := a_nonneg n
  have h := (a_eq_iff n (a n)).1 rfl
  -- aₙ ≤ aₙ₊₁
  have hle : a n ≤ a (n + 1) := by
    rw [le_a_iff]
    push_cast
    linarith [h.1]
  -- aₙ₊₁ < aₙ + 2
  have hlt : a (n + 1) < a n + 2 := by
    rw [← not_le, le_a_iff]
    push_cast
    have : (0 : ℝ) ≤ a n := by exact_mod_cast h0
    nlinarith [h.2]
  omega

/-- (1) b₁ = 2，b₂ = 3，b₃ = 4。 -/
theorem part1 : b 1 = 2 ∧ b 2 = 3 ∧ b 3 = 4 := by
  -- aₙ = 1 となるのは 8/27 ≤ n < 125/27 のときで，a₁ = a₂ = a₃ = 1
  have h1 : a 1 = 1 := by rw [a_eq_iff]; norm_num
  have h2 : a 2 = 1 := by rw [a_eq_iff]; norm_num
  have h3 : a 3 = 1 := by rw [a_eq_iff]; norm_num
  simp only [b, h1, h2, h3]
  norm_num

/-- bₙ₊₁ ≥ bₙ + 6 ならば aₙ₊₁ = aₙ + 1 かつ aₙ ≥ 2
（bₙ₊₁ - bₙ = 1 + aₙ₊₁² - aₙ² ≥ 6 より aₙ₊₁² - aₙ² ≥ 5 で，aₙ₊₁ - aₙ は 0 または 1）。 -/
theorem a_succ_of_six_le {n : ℕ} (h : b (n + 1) ≥ b n + 6) :
    a (n + 1) = a n + 1 ∧ 2 ≤ a n := by
  have h5 : a (n + 1) ^ 2 - a n ^ 2 ≥ 5 := by
    simp only [b] at h
    push_cast at h
    linarith
  rcases a_succ_eq n with he | he
  · rw [he, sub_self] at h5
    norm_num at h5
  · refine ⟨he, ?_⟩
    rw [he] at h5
    nlinarith

/-- (2) bₙ₊₁ ≥ bₙ + 6 をみたす最小の n は 18。 -/
theorem part2 : IsLeast {n : ℕ | 1 ≤ n ∧ b (n + 1) ≥ b n + 6} 18 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · -- a₁₈ = 2，a₁₉ = 3 より b₁₉ - b₁₈ = 1 + 9 - 4 = 6
    have h18 : a 18 = 2 := by rw [a_eq_iff]; norm_num
    have h19 : a 19 = 3 := by rw [a_eq_iff]; norm_num
    simp only [b, h18, h19]
    norm_num
  · -- aₙ₊₁ = aₙ + 1 ≥ 3 より (3 - 1/3)³ = 512/27 ≤ n + 1，すなわち n ≥ 485/27
    rintro n ⟨-, h⟩
    obtain ⟨he, h2⟩ := a_succ_of_six_le h
    have h3 : (3 : ℤ) ≤ a (n + 1) := by omega
    rw [le_a_iff] at h3
    push_cast at h3
    have : (17 : ℝ) < n := by linarith
    exact_mod_cast this

/-- (3) n ≥ 1 のとき (aₙ - 1/3)³ ≤ n < (aₙ + 2/3)³。 -/
theorem part3 (n : ℕ) (_hn : 1 ≤ n) :
    ((a n : ℝ) - 1 / 3) ^ 3 ≤ n ∧ (n : ℝ) < ((a n : ℝ) + 2 / 3) ^ 3 := by
  -- aₙ ≤ ∛n + 1/3 < aₙ + 1 の各辺を 3 乗する
  exact (a_eq_iff n (a n)).1 rfl

/-- n ≥ 1 のとき aₙ³ < bₙ（bₙ ≥ (aₙ - 1/3)³ + aₙ² = aₙ³ + aₙ/3 - 1/27 > aₙ³）。 -/
theorem a_cube_lt_b {n : ℕ} (hn : 1 ≤ n) : a n ^ 3 < b n := by
  have h1 : (1 : ℝ) ≤ a n := by exact_mod_cast one_le_a hn
  have h := (a_eq_iff n (a n)).1 rfl
  have : (a n : ℝ) ^ 3 < b n := by
    simp only [b]
    push_cast
    nlinarith [h.1]
  exact_mod_cast this

/-- n ≥ 1 のとき bₙ < (aₙ + 1)³
（bₙ < (aₙ + 2/3)³ + aₙ² = aₙ³ + 3aₙ² + 4aₙ/3 + 8/27 < (aₙ + 1)³）。 -/
theorem b_lt_a_succ_cube {n : ℕ} (hn : 1 ≤ n) : b n < (a n + 1) ^ 3 := by
  have h1 : (1 : ℝ) ≤ a n := by exact_mod_cast one_le_a hn
  have h := (a_eq_iff n (a n)).1 rfl
  have : (b n : ℝ) < ((a n : ℝ) + 1) ^ 3 := by
    simp only [b]
    push_cast
    nlinarith [h.2]
  exact_mod_cast this

/-- (4) n ≥ 1 のとき bₙ は立方数（整数の 3 乗）でない。 -/
theorem part4 (n : ℕ) (hn : 1 ≤ n) : ¬∃ m : ℤ, b n = m ^ 3 := by
  -- aₙ³ < bₙ < (aₙ + 1)³ で，連続する 2 つの立方数の間にある
  rintro ⟨m, hm⟩
  have hmono := Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)
  have hl : a n < m := hmono.lt_iff_lt.1 (hm ▸ a_cube_lt_b hn)
  have hr : m < a n + 1 := hmono.lt_iff_lt.1 (hm ▸ b_lt_a_succ_cube hn)
  omega

end NyushiMath.YNU.Y2025.LateScience.Problem04
