module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/Medicine/Problem01/README.md)

同じ色の球も区別し，袋に入っている n 個の球を `b : Fin n` で表す。試行を n 回繰り返した結果を
`ω : Fin n → Fin n` で表す（`ω i` は i + 1 回目に取り出した球）。取り出した球は袋に戻すので，
nⁿ 通りの結果はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.Medicine.Problem01

open Finset Filter Topology

/-- 球 b が赤球である：n 個の球 0, 1, …, n - 1 のうち，赤球は 0 の 1 個で，残りの n - 1 個は白球。 -/
def IsRed {n : ℕ} (b : Fin n) : Prop := (b : ℕ) = 0

instance {n : ℕ} (b : Fin n) : Decidable (IsRed b) := inferInstanceAs (Decidable ((b : ℕ) = 0))

/-- 事象 E の確率：試行を n 回繰り返した結果の nⁿ 通りの列 ω（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin n) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / n ^ n

/-- p_n：n 回の試行で赤球を少なくとも 1 回取り出す確率。 -/
def p (n : ℕ) : ℚ := prob n fun ω ↦ ∃ i, IsRed (ω i)

/-- 白球は n - 1 個ある。 -/
theorem card_white {n : ℕ} (hn : 1 ≤ n) : #{b : Fin n | ¬ IsRed b} = n - 1 := by
  have h : ({b : Fin n | ¬ IsRed b} : Finset (Fin n)) = univ.erase ⟨0, hn⟩ := by
    ext b
    rw [mem_filter_univ, mem_erase, IsRed, ne_eq, Fin.ext_iff]
    simp
  rw [h, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- n 回すべて白球が出る結果は (n - 1)ⁿ 通り。 -/
theorem card_all_white {n : ℕ} (hn : 1 ≤ n) :
    #{ω : Fin n → Fin n | ∀ i, ¬ IsRed (ω i)} = (n - 1) ^ n := by
  have h : ({ω : Fin n → Fin n | ∀ i, ¬ IsRed (ω i)} : Finset (Fin n → Fin n)) =
      Fintype.piFinset fun _ ↦ {b | ¬ IsRed b} := by
    ext ω
    simp
  rw [h, Fintype.card_piFinset_const, card_white hn]

/-- n 回すべて白球が出る確率は ((n - 1)/n)ⁿ。 -/
theorem prob_all_white {n : ℕ} (hn : 1 ≤ n) :
    prob n (fun ω ↦ ∀ i, ¬ IsRed (ω i)) = (((n : ℚ) - 1) / n) ^ n := by
  rw [prob, card_all_white hn, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one, div_pow]

/-- 余事象の確率：赤球を少なくとも 1 回取り出す確率は，1 から n 回すべて白球が出る確率を
引いたもの。 -/
theorem p_eq_one_sub {n : ℕ} (hn : 1 ≤ n) :
    p n = 1 - prob n fun ω ↦ ∀ i, ¬ IsRed (ω i) := by
  have hcard : #{ω : Fin n → Fin n | ∃ i, IsRed (ω i)} +
      #{ω : Fin n → Fin n | ∀ i, ¬ IsRed (ω i)} = n ^ n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Fin n)))
      fun ω ↦ ∃ i, IsRed (ω i)
    simpa only [not_exists, card_univ, Fintype.card_fun, Fintype.card_fin] using h
  have hn0 : (n : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by lia))
  rw [p, prob, prob, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hn0]
  exact_mod_cast hcard

/-- (1) p₄ = 175/256。 -/
theorem part1 : p 4 = 175 / 256 := by
  rw [p_eq_one_sub (by norm_num), prob_all_white (by norm_num)]
  norm_num

/-- (2) 1 以上の整数 n について p_n = 1 - ((n - 1)/n)ⁿ。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : p n = 1 - (((n : ℚ) - 1) / n) ^ n := by
  rw [p_eq_one_sub hn, prob_all_white hn]

/-- (3) n → ∞ のとき p_n → 1 - 1/e。 -/
theorem part3 : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 (1 - 1 / Real.exp 1)) := by
  have h : Tendsto (fun n : ℕ ↦ 1 - (1 + (-1 : ℝ) / n) ^ n) atTop (𝓝 (1 - 1 / Real.exp 1)) := by
    rw [one_div, ← Real.exp_neg]
    exact (Real.tendsto_one_add_div_pow_exp (-1)).const_sub 1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hdiv : ((n : ℝ) - 1) / n = 1 + -1 / n := by rw [sub_div, div_self hn0]; ring
  rw [part2 n hn]
  push_cast
  rw [hdiv]

end NyushiMath.OMPU.Y2026.Medicine.Problem01
